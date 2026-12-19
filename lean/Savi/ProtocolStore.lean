import Savi.Protocol
import Savi.Store
import Savi.ProtocolStore.Codec
import Savi.ProtocolStore.RoundTrip
import Savi.ProtocolStore.Ops
import Savi.ProtocolStore.Soundness
import Savi.ProtocolStore.Postgres
import Savi.ProtocolStore.Check

/-!
# Protocol store

The journal of the certified protocol in PostgreSQL beside the store of the
runtime: one protocol move as one transaction, and its checks against the
stored rows.
-/
