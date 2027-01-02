# Changelog

## [1.68.0](https://github.com/Emerging-Patterns/ez/compare/v1.67.0...v1.68.0) (2027-01-02)


### ⚠ BREAKING CHANGES

* **nix:** mkDocs is called mkDocCheck ([#307](https://github.com/Emerging-Patterns/ez/issues/307))

### Features

* **nix:** mkDocs is called mkDocCheck ([#307](https://github.com/Emerging-Patterns/ez/issues/307)) ([9f7270a](https://github.com/Emerging-Patterns/ez/commit/9f7270a3a26c485fd2a41e7f4a5ebfe0f4939975))


### Bug Fixes

* **nix:** mkDocs takes doccmd from its own flake ([#306](https://github.com/Emerging-Patterns/ez/issues/306)) ([08e7473](https://github.com/Emerging-Patterns/ez/commit/08e7473dfe5d4891b64abde3bdd9930121be7ded))

## [1.67.0](https://github.com/Emerging-Patterns/ez/compare/v1.66.0...v1.67.0) (2027-01-02)


### Features

* **nix:** mkDocs checks the Bend code in a project's docs ([#304](https://github.com/Emerging-Patterns/ez/issues/304)) ([27bd1a8](https://github.com/Emerging-Patterns/ez/commit/27bd1a82c9c7f6b478305f3935a27d4847c6d9df))

## [1.66.0](https://github.com/Emerging-Patterns/ez/compare/v1.65.0...v1.66.0) (2027-01-01)


### Features

* publish-as needs no version in ez.toml, ez publish --version says it ([#302](https://github.com/Emerging-Patterns/ez/issues/302)) ([88c05d5](https://github.com/Emerging-Patterns/ez/commit/88c05d5710bed89b97854ff449a68749c704c180))


### Bug Fixes

* ez publish refuses while ez.lock.toml is out of date ([#303](https://github.com/Emerging-Patterns/ez/issues/303)) ([c01ff2e](https://github.com/Emerging-Patterns/ez/commit/c01ff2e5831bd49eab4437b3515f972387f17c88))


### Performance Improvements

* ez lock reads what the sources import once, not every round ([#300](https://github.com/Emerging-Patterns/ez/issues/300)) ([406d6cb](https://github.com/Emerging-Patterns/ez/commit/406d6cbbdc81a3853a4890abb478de44b83b220f))

## [1.65.0](https://github.com/Emerging-Patterns/ez/compare/v1.64.0...v1.65.0) (2027-01-01)


### Bug Fixes

* a lock that cannot be served a member's old hash names the members it can be ([#299](https://github.com/Emerging-Patterns/ez/issues/299)) ([d76d187](https://github.com/Emerging-Patterns/ez/commit/d76d187e3c8ad7f288a6eedfaa3fec44066f6f11))
* ez add says when it puts another package under a key ([#298](https://github.com/Emerging-Patterns/ez/issues/298)) ([2ee852c](https://github.com/Emerging-Patterns/ez/commit/2ee852c33d86d2b6edf3992956bfac9bc484f09f))


### Performance Improvements

* ez lock --upgrade and ez add do less over again in a workspace ([#296](https://github.com/Emerging-Patterns/ez/issues/296)) ([3277ee8](https://github.com/Emerging-Patterns/ez/commit/3277ee861370b9976e194da853129077ce05983c))

## [1.64.0](https://github.com/Emerging-Patterns/ez/compare/v1.63.0...v1.64.0) (2026-12-31)


### Bug Fixes

* a write to ez.toml keeps the comments and keys it has no reason to change ([#293](https://github.com/Emerging-Patterns/ez/issues/293)) ([648a33f](https://github.com/Emerging-Patterns/ez/commit/648a33ffe26014190de32156ddcf3f8c313e4c86))
* ez add leaves a dependency that is there in its place ([#295](https://github.com/Emerging-Patterns/ez/issues/295)) ([b5bee84](https://github.com/Emerging-Patterns/ez/commit/b5bee847fa7138b67d2e711db67409acf8767748))


### Performance Improvements

* ez lock, add and remove no longer slow down with the square of a workspace ([#292](https://github.com/Emerging-Patterns/ez/issues/292)) ([5e743e0](https://github.com/Emerging-Patterns/ez/commit/5e743e02de18ae5e7fa03c2735eb1252bffe83d8))

## [1.63.0](https://github.com/Emerging-Patterns/ez/compare/v1.62.0...v1.63.0) (2026-12-31)


### Bug Fixes

* a value ez cannot write back is refused, never cut or changed ([#290](https://github.com/Emerging-Patterns/ez/issues/290)) ([846b487](https://github.com/Emerging-Patterns/ez/commit/846b487ef23b3968f0215f2476209713530dd1ab))

## [1.62.0](https://github.com/Emerging-Patterns/ez/compare/v1.61.0...v1.62.0) (2026-12-31)


### Bug Fixes

* ez remove in a workspace refuses when it would leave an import unnamed ([#288](https://github.com/Emerging-Patterns/ez/issues/288)) ([ac484e3](https://github.com/Emerging-Patterns/ez/commit/ac484e31b7ff749a0edd87ac75df7d9494c58f20))

## [1.61.0](https://github.com/Emerging-Patterns/ez/compare/v1.60.0...v1.61.0) (2026-12-31)


### Bug Fixes

* ez remove at a workspace root keeps the pins of the shared entries ([#286](https://github.com/Emerging-Patterns/ez/issues/286)) ([687f585](https://github.com/Emerging-Patterns/ez/commit/687f585f207ffa5ac55c734ee7756152fb5e4fa4))

## [1.60.0](https://github.com/Emerging-Patterns/ez/compare/v1.59.0...v1.60.0) (2026-12-31)


### Bug Fixes

* a one-line dependency is refused, not lost ([#285](https://github.com/Emerging-Patterns/ez/issues/285)) ([420bfdb](https://github.com/Emerging-Patterns/ez/commit/420bfdbeb4794260d44ee0a25d3c205f4d4edfec))
* a workspace table that can't be read is never taken for no workspace ([#283](https://github.com/Emerging-Patterns/ez/issues/283)) ([cf90769](https://github.com/Emerging-Patterns/ez/commit/cf9076987f1006a28e32f0c8f922eee251b0eea6))

## [1.59.0](https://github.com/Emerging-Patterns/ez/compare/v1.58.0...v1.59.0) (2026-12-31)


### Bug Fixes

* an upgrade moves the imports of a workspace member whose name moved ([#281](https://github.com/Emerging-Patterns/ez/issues/281)) ([12d20d9](https://github.com/Emerging-Patterns/ez/commit/12d20d98a4710d1b32de3a7fc7f2d71f1e3bcdb7))

## [1.58.0](https://github.com/Emerging-Patterns/ez/compare/v1.57.0...v1.58.0) (2026-12-31)


### Features

* a workspace can share the version of a dependency ([#278](https://github.com/Emerging-Patterns/ez/issues/278)) ([18162c6](https://github.com/Emerging-Patterns/ez/commit/18162c66a9bff6864fe137df10a94063420c658b))
* ez add --workspace shares a dependency ([#280](https://github.com/Emerging-Patterns/ez/issues/280)) ([0613d14](https://github.com/Emerging-Patterns/ez/commit/0613d1451a3f441695bea46fe78fc80d4eedb5fd))

## [1.57.0](https://github.com/Emerging-Patterns/ez/compare/v1.56.0...v1.57.0) (2026-12-31)


### Bug Fixes

* an upgrade that changes a workspace member moves the imports of it ([#276](https://github.com/Emerging-Patterns/ez/issues/276)) ([442f83f](https://github.com/Emerging-Patterns/ez/commit/442f83fb6792fedc120dc13b77c6fdb5ad8a732a))

## [1.56.0](https://github.com/Emerging-Patterns/ez/compare/v1.55.0...v1.56.0) (2026-12-31)


### Performance Improvements

* ez lock --upgrade at a workspace root works out its World once ([#274](https://github.com/Emerging-Patterns/ez/issues/274)) ([e8bca32](https://github.com/Emerging-Patterns/ez/commit/e8bca32e1a74445d8669850ad7f50a5bece74a12))

## [1.55.0](https://github.com/Emerging-Patterns/ez/compare/v1.54.0...v1.55.0) (2026-12-31)


### Features

* add Nix flake template under examples/flake ([#270](https://github.com/Emerging-Patterns/ez/issues/270)) ([8bcfeb5](https://github.com/Emerging-Patterns/ez/commit/8bcfeb53173e0edc3651c86342a94ebc87a0677b))


### Bug Fixes

* ez tool finds a workspace's tools from any of its packages ([#273](https://github.com/Emerging-Patterns/ez/issues/273)) ([7bae58b](https://github.com/Emerging-Patterns/ez/commit/7bae58bc5ca6a7dc66b4ab2777d4eb566766a83f))

## [1.54.0](https://github.com/Emerging-Patterns/ez/compare/v1.53.0...v1.54.0) (2026-12-30)


### Features

* a package brings the ones of its repository it imports along ([#267](https://github.com/Emerging-Patterns/ez/issues/267)) ([9346bf0](https://github.com/Emerging-Patterns/ez/commit/9346bf0fc8dd7ad034baa646f6a16d070c8e98e9))
* ez add takes a package of a repository by name ([#266](https://github.com/Emerging-Patterns/ez/issues/266)) ([d7a6065](https://github.com/Emerging-Patterns/ez/commit/d7a6065c5e735b078569459baa7f78fe078737bb))
* ez names a package that came along from two commits of a repository ([#268](https://github.com/Emerging-Patterns/ez/issues/268)) ([172c228](https://github.com/Emerging-Patterns/ez/commit/172c22806fd1c2a80396e55110c1386ae1e4675c))


### Bug Fixes

* a workspace member's hash covers the files ez add takes ([#265](https://github.com/Emerging-Patterns/ez/issues/265)) ([bd0fa6c](https://github.com/Emerging-Patterns/ez/commit/bd0fa6c5d624713920e24161d5a9b813b83f66eb))

## [1.53.0](https://github.com/Emerging-Patterns/ez/compare/v1.52.0...v1.53.0) (2026-12-29)


### Features

* say when a project holds two versions of a package ([#261](https://github.com/Emerging-Patterns/ez/issues/261)) ([611099c](https://github.com/Emerging-Patterns/ez/commit/611099cfbccd5f8dd88de35f53ed91bf3639da3b))

## [1.52.0](https://github.com/Emerging-Patterns/ez/compare/v1.51.0...v1.52.0) (2026-12-29)


### Performance Improvements

* ez lock and ez doctor take half the time ([#259](https://github.com/Emerging-Patterns/ez/issues/259)) ([05497d4](https://github.com/Emerging-Patterns/ez/commit/05497d4e7095ee2a9c0f71e0328ed627ed035a0b))

## [1.51.0](https://github.com/Emerging-Patterns/ez/compare/v1.50.0...v1.51.0) (2026-12-29)


### Performance Improvements

* ez tool run reads a tool's lock once a round ([#257](https://github.com/Emerging-Patterns/ez/issues/257)) ([9574b5d](https://github.com/Emerging-Patterns/ez/commit/9574b5dee26913ad8293febb4b0f118d06ff05d9))

## [1.50.0](https://github.com/Emerging-Patterns/ez/compare/v1.49.0...v1.50.0) (2026-12-29)


### Performance Improvements

* ez makes a directory only when a write needs it ([#255](https://github.com/Emerging-Patterns/ez/issues/255)) ([89bee0b](https://github.com/Emerging-Patterns/ez/commit/89bee0b88d03f27c9e1267a5a33d59feb735348c))

## [1.49.0](https://github.com/Emerging-Patterns/ez/compare/v1.48.0...v1.49.0) (2026-12-29)


### Performance Improvements

* read each package's imports once per walk ([#252](https://github.com/Emerging-Patterns/ez/issues/252)) ([c33829d](https://github.com/Emerging-Patterns/ez/commit/c33829d46e8a9a0a49b789065944b9e5acc19ccb))

## [1.48.0](https://github.com/Emerging-Patterns/ez/compare/v1.47.0...v1.48.0) (2026-12-29)


### Performance Improvements

* ez doctor makes its plan once, and a package's files are hashed once ([#250](https://github.com/Emerging-Patterns/ez/issues/250)) ([e68461d](https://github.com/Emerging-Patterns/ez/commit/e68461d67fe0746197d80e57b105772bcdd53b82))

## [1.47.0](https://github.com/Emerging-Patterns/ez/compare/v1.46.0...v1.47.0) (2026-12-28)


### Features

* ez lock --upgrade moves hub tools to their newest version ([#248](https://github.com/Emerging-Patterns/ez/issues/248)) ([7155bdf](https://github.com/Emerging-Patterns/ez/commit/7155bdfcff10af78b93469f0861d9cdecc1d5f48))

## [1.46.0](https://github.com/Emerging-Patterns/ez/compare/v1.45.0...v1.46.0) (2026-12-28)


### Features

* ez lock --upgrade moves hub packages to their newest version ([#246](https://github.com/Emerging-Patterns/ez/issues/246)) ([b3567d1](https://github.com/Emerging-Patterns/ez/commit/b3567d1e85f8ee0db8838c5b5305372fdc003baf))

## [1.45.0](https://github.com/Emerging-Patterns/ez/compare/v1.44.0...v1.45.0) (2026-12-28)


### Features

* ez add --rename NAME replaces NAME whatever its source ([#244](https://github.com/Emerging-Patterns/ez/issues/244)) ([0bd9551](https://github.com/Emerging-Patterns/ez/commit/0bd9551b2e9a00982e8f69315781c111e3ab0dd6))

## [1.44.0](https://github.com/Emerging-Patterns/ez/compare/v1.43.0...v1.44.0) (2026-12-28)


### Features

* ez add NAME adds the newest version of a hub package ([#242](https://github.com/Emerging-Patterns/ez/issues/242)) ([d1e4857](https://github.com/Emerging-Patterns/ez/commit/d1e48572d463b41b4aaa6d727d6fea27388fddea))

## [1.43.0](https://github.com/Emerging-Patterns/ez/compare/v1.42.0...v1.43.0) (2026-12-28)


### Features

* ez lock keeps the hub packages it fetched ([#240](https://github.com/Emerging-Patterns/ez/issues/240)) ([f404a46](https://github.com/Emerging-Patterns/ez/commit/f404a4666b9b7edddc6b852c16158bf3b6223506))

## [1.42.0](https://github.com/Emerging-Patterns/ez/compare/v1.41.0...v1.42.0) (2026-12-28)


### Bug Fixes

* **deps:** ezhttp 0.33.0, snap 1.7.0, so a hub URL with a bad port says so ([#237](https://github.com/Emerging-Patterns/ez/issues/237)) ([2fdbe1d](https://github.com/Emerging-Patterns/ez/commit/2fdbe1d4b20a5ad6fd53930243c931494423a6e9))
* read a package bend fetched itself, which has no manifest file ([#238](https://github.com/Emerging-Patterns/ez/issues/238)) ([ec20836](https://github.com/Emerging-Patterns/ez/commit/ec20836840c82d29292deae8df7cb61f838d03a3))

## [1.41.0](https://github.com/Emerging-Patterns/ez/compare/v1.40.0...v1.41.0) (2026-12-28)


### Bug Fixes

* **lock:** say that `ez add` moves a hub pin ([#235](https://github.com/Emerging-Patterns/ez/issues/235)) ([5d3534a](https://github.com/Emerging-Patterns/ez/commit/5d3534a9499be9ab134a86225b66ab75218ffb4b))

## [1.40.0](https://github.com/Emerging-Patterns/ez/compare/v1.39.0...v1.40.0) (2026-12-28)


### Features

* ez tree shows what a project depends on ([#233](https://github.com/Emerging-Patterns/ez/issues/233)) ([3f76d88](https://github.com/Emerging-Patterns/ez/commit/3f76d8843c4f00dd6df4489a56a9ef2a28097d09))

## [1.39.0](https://github.com/Emerging-Patterns/ez/compare/v1.38.0...v1.39.0) (2026-12-28)


### Features

* **deps:** shake 0.10.0, so a mistyped command names the one it is close to ([#230](https://github.com/Emerging-Patterns/ez/issues/230)) ([1ae23cb](https://github.com/Emerging-Patterns/ez/commit/1ae23cb2368e99c34282f48c0c304c1b01c67e52))

## [1.38.0](https://github.com/Emerging-Patterns/ez/compare/v1.37.0...v1.38.0) (2026-12-28)


### Features

* ez tool takes a hub package by its name and version ([#228](https://github.com/Emerging-Patterns/ez/issues/228)) ([1e3d7bc](https://github.com/Emerging-Patterns/ez/commit/1e3d7bc0f11b11a109aba274db9eca6c4e8a1676))

## [1.37.0](https://github.com/Emerging-Patterns/ez/compare/v1.36.0...v1.37.0) (2026-12-28)


### Bug Fixes

* ez tool refuses a pin edited since the lock was made ([#225](https://github.com/Emerging-Patterns/ez/issues/225)) ([2823e40](https://github.com/Emerging-Patterns/ez/commit/2823e40f606245672f4b96b08a9db6aed58ada2c))

## [1.36.0](https://github.com/Emerging-Patterns/ez/compare/v1.35.0...v1.36.0) (2026-12-28)


### Features

* pin a tool by its hub name ([#223](https://github.com/Emerging-Patterns/ez/issues/223)) ([ace244f](https://github.com/Emerging-Patterns/ez/commit/ace244f18dcb09a2c22fab21f8617ace52d763c9))

## [1.35.0](https://github.com/Emerging-Patterns/ez/compare/v1.34.0...v1.35.0) (2026-12-28)


### Performance Improvements

* ez tool reads the project's lock once ([#221](https://github.com/Emerging-Patterns/ez/issues/221)) ([685323e](https://github.com/Emerging-Patterns/ez/commit/685323e48dd2168f8f5444158cfdf60e728a9f45))

## [1.34.0](https://github.com/Emerging-Patterns/ez/compare/v1.33.0...v1.34.0) (2026-12-28)


### Features

* ez --version, and ez doctor names the ez it runs ([#217](https://github.com/Emerging-Patterns/ez/issues/217)) ([1acf67e](https://github.com/Emerging-Patterns/ez/commit/1acf67e659e15c9e905c156643894750b85ec17c))

## [1.33.0](https://github.com/Emerging-Patterns/ez/compare/v1.32.0...v1.33.0) (2026-12-26)


### Performance Improvements

* **add:** walk the package once ([#212](https://github.com/Emerging-Patterns/ez/issues/212)) ([1cc9012](https://github.com/Emerging-Patterns/ez/commit/1cc9012c94379b0433a8fa515683462ab22aa4f5))
* **nar:** write a checkout's NAR without copying it over and over ([#213](https://github.com/Emerging-Patterns/ez/issues/213)) ([fc2200d](https://github.com/Emerging-Patterns/ez/commit/fc2200d3afa7df96bf852dc92fc9675b8b1c824c))

## [1.32.0](https://github.com/Emerging-Patterns/ez/compare/v1.31.0...v1.32.0) (2026-12-26)


### Performance Improvements

* **lock:** read a source's imports once, and plan once ([#209](https://github.com/Emerging-Patterns/ez/issues/209)) ([b05c8b1](https://github.com/Emerging-Patterns/ez/commit/b05c8b18ac48f171e0bcc4738195fd8e883c16b7))
* **pkg:** count a package's lines once while walking it ([#210](https://github.com/Emerging-Patterns/ez/issues/210)) ([131bafd](https://github.com/Emerging-Patterns/ez/commit/131bafde93207272adb1d07256ec9cd70f1646d6))

## [1.31.0](https://github.com/Emerging-Patterns/ez/compare/v1.30.0...v1.31.0) (2026-12-26)


### Performance Improvements

* **hub:** keep connections to the hub open for the whole command ([#207](https://github.com/Emerging-Patterns/ez/issues/207)) ([c8ecc24](https://github.com/Emerging-Patterns/ez/commit/c8ecc247f540ccfdda0cdef499a80606ba021f92))

## [1.30.0](https://github.com/Emerging-Patterns/ez/compare/v1.29.0...v1.30.0) (2026-12-26)


### Bug Fixes

* **add:** suggest the file a hub package is named after ([#205](https://github.com/Emerging-Patterns/ez/issues/205)) ([c14f713](https://github.com/Emerging-Patterns/ez/commit/c14f7136dcedc0734bdaa78fb2e4288ec9ddb5e8))

## [1.29.0](https://github.com/Emerging-Patterns/ez/compare/v1.28.0...v1.29.0) (2026-12-25)


### Bug Fixes

* **hub:** ask once more when the hub does not answer in time ([#203](https://github.com/Emerging-Patterns/ez/issues/203)) ([f46bcc8](https://github.com/Emerging-Patterns/ez/commit/f46bcc8a4156a3387ad160292eab2fbe005436b1))


### Performance Improvements

* **fetch:** ask the hub for a package's files side by side ([#202](https://github.com/Emerging-Patterns/ez/issues/202)) ([8beb775](https://github.com/Emerging-Patterns/ez/commit/8beb7751c3c41a1ddccdb01e03579fe729650edc))

## [1.28.0](https://github.com/Emerging-Patterns/ez/compare/v1.27.0...v1.28.0) (2026-12-25)


### Bug Fixes

* **add:** resolve what ez.toml asks for when the lock holds no pin ([#200](https://github.com/Emerging-Patterns/ez/issues/200)) ([4dff167](https://github.com/Emerging-Patterns/ez/commit/4dff16716fa488abb8fbf85f758496a2fbfcaee2))

## [1.27.0](https://github.com/Emerging-Patterns/ez/compare/v1.26.0...v1.27.0) (2026-12-25)


### Features

* **add:** keep several versions of a package with --rename ([#198](https://github.com/Emerging-Patterns/ez/issues/198)) ([8d03d26](https://github.com/Emerging-Patterns/ez/commit/8d03d26fabd82cd3394dfea1b9eed6f82459a845))

## [1.26.0](https://github.com/Emerging-Patterns/ez/compare/v1.25.0...v1.26.0) (2026-12-25)


### Bug Fixes

* **lint:** bolt 1.88.0, shorter ez.toml ([#197](https://github.com/Emerging-Patterns/ez/issues/197)) ([81cc53d](https://github.com/Emerging-Patterns/ez/commit/81cc53dab5db7ec582295d1b93c9f7d9383535b2))
* **lock:** keep the name a git package is imported by when the lock is lost ([#195](https://github.com/Emerging-Patterns/ez/issues/195)) ([a654979](https://github.com/Emerging-Patterns/ez/commit/a654979ca9515a5192a87524064fa883ad736faf))

## [1.25.0](https://github.com/Emerging-Patterns/ez/compare/v1.24.0...v1.25.0) (2026-12-25)


### Features

* **lock:** read a locked hub package from its tree on disk ([#192](https://github.com/Emerging-Patterns/ez/issues/192)) ([bc3a135](https://github.com/Emerging-Patterns/ez/commit/bc3a135a06796fc3f4de1d961e89e1bfeacb96d4))


### Performance Improvements

* **lock:** stop reading a source at the end of its header ([#193](https://github.com/Emerging-Patterns/ez/issues/193)) ([4b31935](https://github.com/Emerging-Patterns/ez/commit/4b31935cd424825a468f43befa80427e1f28f34f))

## [1.24.0](https://github.com/Emerging-Patterns/ez/compare/v1.23.0...v1.24.0) (2026-12-25)


### Features

* **ledger:** write ez.toml as what was asked for ([#190](https://github.com/Emerging-Patterns/ez/issues/190)) ([577c6cd](https://github.com/Emerging-Patterns/ez/commit/577c6cdc5d70241030ebd62f9cb44ce132bb8c24))

## [1.23.0](https://github.com/Emerging-Patterns/ez/compare/v1.22.0...v1.23.0) (2026-12-25)


### Bug Fixes

* **add:** stop when a tool in ez.toml is not locked yet ([#188](https://github.com/Emerging-Patterns/ez/issues/188)) ([c90aead](https://github.com/Emerging-Patterns/ez/commit/c90aead7ed42440f2a662ff1e197b80c2edea1bb))

## [1.22.0](https://github.com/Emerging-Patterns/ez/compare/v1.21.0...v1.22.0) (2026-12-25)


### Features

* **lock:** resolve what ez.toml asks for and the lock has no pin for ([#186](https://github.com/Emerging-Patterns/ez/issues/186)) ([a76ac9f](https://github.com/Emerging-Patterns/ez/commit/a76ac9f56f079f071aff2286479c833f19d8acfe))

## [1.21.0](https://github.com/Emerging-Patterns/ez/compare/v1.20.0...v1.21.0) (2026-12-25)


### Features

* **ledger:** read ez.toml with the pins its lock holds ([#184](https://github.com/Emerging-Patterns/ez/issues/184)) ([f2f7ea7](https://github.com/Emerging-Patterns/ez/commit/f2f7ea7c639c3c0812b5bcf60896de8bedad5804))

## [1.20.0](https://github.com/Emerging-Patterns/ez/compare/v1.19.0...v1.20.0) (2026-12-25)


### Features

* **lock:** record what every dependency resolved to ([#182](https://github.com/Emerging-Patterns/ez/issues/182)) ([2fc4e0b](https://github.com/Emerging-Patterns/ez/commit/2fc4e0b57c94bf8f88b1bf90b71ee66444ec234e))

## [1.19.0](https://github.com/Emerging-Patterns/ez/compare/v1.18.0...v1.19.0) (2026-12-25)


### Features

* **add:** move a dependency everywhere it is used ([#180](https://github.com/Emerging-Patterns/ez/issues/180)) ([a8db843](https://github.com/Emerging-Patterns/ez/commit/a8db8436a5ba222df28eac363e0d74cc813ddc98))

## [1.18.0](https://github.com/Emerging-Patterns/ez/compare/v1.17.0...v1.18.0) (2026-11-16)


### Bug Fixes

* **deps:** eztoml 0.11.0, snap 1.6.0, shake 0.9.0, ezhttp 0.26.0 ([#176](https://github.com/Emerging-Patterns/ez/issues/176)) ([7bfbba2](https://github.com/Emerging-Patterns/ez/commit/7bfbba21ec8f386fd69400f2e015c4b3a8f532da))

## [1.17.0](https://github.com/Emerging-Patterns/ez/compare/v1.16.0...v1.17.0) (2026-11-16)


### Bug Fixes

* **lint:** coverage at error ([#174](https://github.com/Emerging-Patterns/ez/issues/174)) ([24333be](https://github.com/Emerging-Patterns/ez/commit/24333be729624193f3a27b0eee96da1fbc0d0f83))
* **lint:** ez 1.16.0, bolt 1.65.0; clear bolt findings ([#173](https://github.com/Emerging-Patterns/ez/issues/173)) ([5431805](https://github.com/Emerging-Patterns/ez/commit/5431805f9de81aa29cb17043ac991769a04a53c9))

## [1.16.0](https://github.com/Emerging-Patterns/ez/compare/v1.15.0...v1.16.0) (2026-11-15)


### Bug Fixes

* **nix:** mkLint runs `bolt check` for bolt 1.65.0 and later ([#170](https://github.com/Emerging-Patterns/ez/issues/170)) ([4bf4b46](https://github.com/Emerging-Patterns/ez/commit/4bf4b464c09b4621d8c14356bb63d28138c641a7))

## [1.15.0](https://github.com/Emerging-Patterns/ez/compare/v1.14.0...v1.15.0) (2026-11-09)


### Bug Fixes

* **deps:** import eztoml, snap, shake and ezhttp by hub name ([#168](https://github.com/Emerging-Patterns/ez/issues/168)) ([6692731](https://github.com/Emerging-Patterns/ez/commit/669273130f454c399e61d57555f57227dee9a3c5))

## [1.14.0](https://github.com/Emerging-Patterns/ez/compare/v1.13.0...v1.14.0) (2026-11-08)


### ⚠ BREAKING CHANGES

* ez's 0x hash for a package with a README.md beside its entry now covers that README, as bend 2.0.40's `--publish` does, so `ez add` and `ez publish` name such a package differently than before. ez needs bend 2.0.40 or later. Ledgers written before keep their names.

### Features

* build, check and hash packages as bend 2.0.40 does ([#165](https://github.com/Emerging-Patterns/ez/issues/165)) ([35ace28](https://github.com/Emerging-Patterns/ez/commit/35ace28d9578d8809a55d16941b0633e8fa774f5))

## [1.13.0](https://github.com/Emerging-Patterns/ez/compare/v1.12.0...v1.13.0) (2026-10-25)


### Bug Fixes

* **nix:** put ez on the dev shell's PATH ([#159](https://github.com/Emerging-Patterns/ez/issues/159)) ([f9ab7cd](https://github.com/Emerging-Patterns/ez/commit/f9ab7cdccfaf772b78cd400f8d27cdbcc5aa2257))

## [1.12.0](https://github.com/Emerging-Patterns/ez/compare/v1.11.0...v1.12.0) (2026-10-25)


### Features

* **nix:** build and check on x86_64-linux, aarch64-linux and aarch64-darwin ([#155](https://github.com/Emerging-Patterns/ez/issues/155)) ([e21a5e0](https://github.com/Emerging-Patterns/ez/commit/e21a5e01cbf9b50aa0056e150ef9ef3abbd188ed))

## [1.11.0](https://github.com/Emerging-Patterns/ez/compare/v1.10.0...v1.11.0) (2026-10-25)


### Bug Fixes

* **deps:** snap v1.4.0 ([#156](https://github.com/Emerging-Patterns/ez/issues/156)) ([8319c26](https://github.com/Emerging-Patterns/ez/commit/8319c26aa01a95aabce9dcdd577c0e0980451442))

## [1.10.0](https://github.com/Emerging-Patterns/ez/compare/v1.9.0...v1.10.0) (2026-10-24)


### Features

* uv-style workspaces (EZ-WS-1 to EZ-WS-10) ([#153](https://github.com/Emerging-Patterns/ez/issues/153)) ([2aaa270](https://github.com/Emerging-Patterns/ez/commit/2aaa270e10d40c56c3f4e2d69bc47959c51273e4))

## [1.9.0](https://github.com/Emerging-Patterns/ez/compare/v1.8.0...v1.9.0) (2026-10-23)


### Features

* **add:** ez add and ez remove write the lock with the ledger ([#146](https://github.com/Emerging-Patterns/ez/issues/146)) ([3ed2cca](https://github.com/Emerging-Patterns/ez/commit/3ed2ccacd70af0044c8e74b65a878f2f711127da))

## [1.8.0](https://github.com/Emerging-Patterns/ez/compare/v1.7.0...v1.8.0) (2026-10-23)


### Bug Fixes

* **deps:** ezhttp v0.14.0 ([#148](https://github.com/Emerging-Patterns/ez/issues/148)) ([ad12d9e](https://github.com/Emerging-Patterns/ez/commit/ad12d9e00754a326c8f50b84504681a609431fa0))

## [1.7.0](https://github.com/Emerging-Patterns/ez/compare/v1.6.0...v1.7.0) (2026-10-23)


### ⚠ BREAKING CHANGES

* ez needs bend 2.0.38. ez's runtime options go between +RTS and -RTS (`ez +RTS --threads 4 -RTS lock`); `--threads`, `--gpu`, `--gpu-build` and `--bend-help` now reach ez and are refused as unknown flags, and a `--` reaches ez instead of being dropped. Runtime options for a program `ez tool run` starts go after a `--RTS` (`ezx Emerging-Patterns/bolt --RTS +RTS --gpu off -RTS`).

### Features

* build and check ez on bend 2.0.38 ([#141](https://github.com/Emerging-Patterns/ez/issues/141)) ([7b893ab](https://github.com/Emerging-Patterns/ez/commit/7b893ab1ad0477491339ca59f193ca82d3130bcb))

## [1.6.0](https://github.com/Emerging-Patterns/ez/compare/v1.5.0...v1.6.0) (2026-10-23)


### Bug Fixes

* **nix:** lay the lock's [names] in bend-lib.nix ([#140](https://github.com/Emerging-Patterns/ez/issues/140)) ([bf65816](https://github.com/Emerging-Patterns/ez/commit/bf65816aea44aecc29412468e7fa329b12756746))

## [1.5.0](https://github.com/Emerging-Patterns/ez/compare/v1.4.0...v1.5.0) (2026-09-30)


### Bug Fixes

* fuels from their inputs; bolt v1.12.0 ([#134](https://github.com/Emerging-Patterns/ez/issues/134)) ([baf3a27](https://github.com/Emerging-Patterns/ez/commit/baf3a27cc8f53cd90a0d5ce3f318e2694b682260))

## [1.4.0](https://github.com/Emerging-Patterns/ez/compare/v1.3.0...v1.4.0) (2026-09-30)


### ⚠ BREAKING CHANGES

* publish the whole ez program as the hub package ezx ([#130](https://github.com/Emerging-Patterns/ez/issues/130))

### Features

* publish the whole ez program as the hub package ezx ([#130](https://github.com/Emerging-Patterns/ez/issues/130)) ([5c530ef](https://github.com/Emerging-Patterns/ez/commit/5c530efbcce903c0fcb07e2a20692f072c6f9145))

## [1.3.0](https://github.com/Emerging-Patterns/ez/compare/v1.2.0...v1.3.0) (2026-09-30)


### ⚠ BREAKING CHANGES

* move ez to bend 2.0.34 ([#125](https://github.com/Emerging-Patterns/ez/issues/125))

### Features

* move ez to bend 2.0.34 ([#125](https://github.com/Emerging-Patterns/ez/issues/125)) ([8748a35](https://github.com/Emerging-Patterns/ez/commit/8748a3505c2b46c0320cf3345eb743443dd8f2f5))

## [1.2.0](https://github.com/Emerging-Patterns/ez/compare/v1.1.0...v1.2.0) (2026-09-25)


### Bug Fixes

* move the library from manifest/ to ledger/ so ez can go on the hub ([#119](https://github.com/Emerging-Patterns/ez/issues/119)) ([f702841](https://github.com/Emerging-Patterns/ez/commit/f70284165b77a0416a77a649f5ca7ab55e135e4b))

## [1.1.0](https://github.com/Emerging-Patterns/ez/compare/v1.0.0...v1.1.0) (2026-09-25)


### ⚠ BREAKING CHANGES

* **deps:** ez.toml and ez.lock.toml are now written in eztoml 0.4.0's layout (implied [deps]/[packages] headers, bare 0x table names, no blank lines between sections); the next `ez lock` rewrites an old-format lock once. Old-format files still read. ez before 1.1 can fetch and check from a new-format lock, but its doctor calls it out of date and its lock writes the old layout back. Usage errors show the failing command's usage line, and a repeated option (e.g. `--package x --package y`) is refused (shake 0.2.0).

### Features

* **deps:** shake 0.2.0, snap 1.0.0, eztoml 0.4.0, ezhttp 0.5.0, sha256 from the hub ([#118](https://github.com/Emerging-Patterns/ez/issues/118)) ([04bcef8](https://github.com/Emerging-Patterns/ez/commit/04bcef89d63d45b8bb171617a94efc6e9f880091))


### Bug Fixes

* build the fresh check after ez so CI does not run out of memory ([#115](https://github.com/Emerging-Patterns/ez/issues/115)) ([df6d616](https://github.com/Emerging-Patterns/ez/commit/df6d61683c3a20767ad87f89bfa5f446a5075a02))

## [1.0.0](https://github.com/Emerging-Patterns/ez/compare/v0.1.0...v1.0.0) (2026-09-24)


### Features

* ez add &lt;name&gt;@&lt;version&gt; adds a named hub dependency ([#111](https://github.com/Emerging-Patterns/ez/issues/111)) ([052f7e8](https://github.com/Emerging-Patterns/ez/commit/052f7e8edaeeb0cb4578e1b58e3bfb8560dee8e5))
* ez init lays out main.bend and src, and ez publish shows the hub description ([#113](https://github.com/Emerging-Patterns/ez/issues/113)) ([df5f0b9](https://github.com/Emerging-Patterns/ez/commit/df5f0b9174407592be25b31473028596a00605ed))
* ez publish publishes by name with publish-as and version ([#112](https://github.com/Emerging-Patterns/ez/issues/112)) ([edd4448](https://github.com/Emerging-Patterns/ez/commit/edd4448ed80bea0cc04f0e98b4ba6bc5ff953f10))
* ez publish refuses a package whose hub imports are not on the hub ([#114](https://github.com/Emerging-Patterns/ez/issues/114)) ([b566856](https://github.com/Emerging-Patterns/ez/commit/b566856d3e9ac65d49e42ee1be5055092873e606))
* ezx and ez tool run a plain Bend repository, as uvx does ([#108](https://github.com/Emerging-Patterns/ez/issues/108)) ([d5ec51a](https://github.com/Emerging-Patterns/ez/commit/d5ec51a021b80701abb6cf6ecb524fb0e8c4ec05))
* named hub imports, locked by name and hash ([#110](https://github.com/Emerging-Patterns/ez/issues/110)) ([88391e9](https://github.com/Emerging-Patterns/ez/commit/88391e989ea58414b59dc0f5b8204e665bff2183))
