# SPDX-License-Identifier: MIT
"""Accept changes in VizieR header comments or newline conventions only."""
from hashlib import sha256

ROWS = {
    "gaia.tsv": "01b62f9f3531f8862f7b968dc82f13a699bfa9dce2762c70fd0dfeddfde8c63a",
    "tablea1.tsv": "0c7b62678849b460a9a5c895b9f222948bffd4ad48d086f77fb658ba1a2fe3c5"
}


def check_tsv(path):
    rows = path.read_bytes().splitlines()
    data = b"\n".join(row for row in rows if row.strip() and not row.startswith(b"#")) + b"\n"
    if sha256(data).hexdigest() != ROWS[path.name]:
        raise ValueError(f"VizieR rows differ from the frozen extract: {path.name}")
