| Program | crust-svm ELF bytes | rustc SBF stripped ELF bytes |
|---|---:|---:|
| counter | 1696 | 1896 |
| vault | 3352 | 3512 |
| ledger | 3952 | 3864 |
| pool | 2480 | 3000 |

| Program / instruction | Accepted | Rejected | Rent excluded | Mismatched | crust-svm CU min/max/upper median | rustc SBF CU min/max/upper median |
|---|---:|---:|---:|---:|---|---|
| counter / increment | 40 | 100 | 0 | 0 | 87/87/87 | 89/89/89 |
| counter / initialize | 40 | 80 | 0 | 0 | 72/72/72 | 80/80/80 |
| vault / open | 40 | 90 | 0 | 0 | 106/106/106 | 115/115/115 |
| vault / record_deposit | 40 | 90 | 0 | 0 | 67/67/67 | 73/73/73 |
| vault / shut | 40 | 100 | 0 | 0 | 116/116/116 | 109/109/109 |
| vault / withdraw | 40 | 120 | 0 | 0 | 142/142/142 | 143/143/143 |
| ledger / create_mint | 40 | 80 | 0 | 0 | 77/77/77 | 87/87/87 |
| ledger / mint_to | 40 | 120 | 0 | 0 | 154/154/154 | 151/151/151 |
| ledger / open_holding | 40 | 90 | 0 | 0 | 115/115/115 | 123/123/123 |
| ledger / transfer | 40 | 120 | 0 | 0 | 153/153/153 | 139/139/139 |
| pool / create | 40 | 100 | 0 | 0 | 89/89/89 | 95/95/95 |
| pool / swap_x_for_y | 40 | 130 | 0 | 0 | 153/157/157 | 207/207/207 |
