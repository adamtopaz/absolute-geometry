"""Build the dated working edition with the Typst Python bindings."""
import argparse
import datetime as dt
import hashlib
from pathlib import Path
import sys

import typst


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true",
                        help="compare a fresh build with the PDF in the repository")
    args = parser.parse_args()

    root = Path(__file__).resolve().parent
    src = root / "src"
    day = dt.date.fromisoformat((root / "EDITION").read_text().strip())
    midnight = dt.datetime.combine(day, dt.time(), tzinfo=dt.timezone.utc)
    target = root / "absolute-geometry.pdf"
    try:
        pdf, warnings = typst.compile_with_warnings(
            str(src / "book.typ"), root=str(src),
            ignore_system_fonts=True, timestamp=int(midnight.timestamp())
        )
    except typst.TypstError as error:
        print(error.diagnostic, file=sys.stderr)
        return 1
    for warning in warnings:
        print(warning.diagnostic, file=sys.stderr)
    if warnings:
        return 1

    if args.check:
        if not target.exists() or pdf != target.read_bytes():
            print("The compiled PDF differs from the file in the repository.",
                  file=sys.stderr)
            return 1
        print("Verified", target.name)
    else:
        target.write_bytes(pdf)
        print("Built", target.name)
    print("SHA-256", hashlib.sha256(pdf).hexdigest())
    return 0


if __name__ == "__main__":
    sys.exit(main())
