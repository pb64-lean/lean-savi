import Savi.ProtocolStore.Ops

/-!
# The protocol over PostgreSQL

The backend of the protocol's checked queries on the generated queries and
the transactions of a connection, and one protocol move as one of its
transactions (`runMoveWith`).
-/

namespace Savi.ProtocolStore

open Savi.Protocol Savi.Store SaviDb.Queries

namespace PostgresProtocol

/-- The generated queries of the runtime and of the protocol on a session. -/
def session (conn : Session) : ProtocolSqlSession DbM where
  toSqlSession := Postgres.sqlSession conn
  lockProtocol p := DbM.query (LockProtocol.run conn p)
  selectProtocolOffers p := DbM.query (SelectProtocolOffers.run conn p)
  selectProtocolReleases p := DbM.query (SelectProtocolReleases.run conn p)
  selectProtocolStudies p := DbM.query (SelectProtocolStudies.run conn p)
  selectProtocolAllocations p := DbM.query (SelectProtocolAllocations.run conn p)
  selectProtocolCommitments p := DbM.query (SelectProtocolCommitments.run conn p)
  selectProtocolDeliveries p := DbM.query (SelectProtocolDeliveries.run conn p)
  insertProtocolOffer p := DbM.query (InsertProtocolOffer.run conn p)
  insertProtocolRelease p := DbM.query (InsertProtocolRelease.run conn p)
  insertProtocolStudy p := DbM.query (InsertProtocolStudy.run conn p)
  updateProtocolPaused p := DbM.query (UpdateProtocolPaused.run conn p)
  insertProtocolAllocation p := DbM.query (InsertProtocolAllocation.run conn p)
  insertProtocolCommitment p := DbM.query (InsertProtocolCommitment.run conn p)
  insertProtocolDelivery p := DbM.query (InsertProtocolDelivery.run conn p)

/-- The PostgreSQL backend of the protocol: the generated queries in the
transactions of a connection. -/
def backend (conn : Conn) : ProtocolSqlBackend DbM where
  Session := Session
  ops := session
  transact := transaction conn

variable {O : Type}

/-- One protocol move over PostgreSQL as one transaction of the connection,
its tickets drawn by `draw`: `runMoveWith` on the generated queries. A move
the protocol refuses fails with `refusedPolicy`, a transition the runtime
refuses with its `refused` error; either rolls the transaction back. -/
def runMove (A : Authority O) (codec : OutcomeCodec O) (conn : Conn)
    (draw : Std.Async.Async Ticket) (move : Move O) : DbM Reply :=
  letI : TicketSource DbM := ⟨monadLift draw⟩
  runMoveWith (backend conn) A codec move

end PostgresProtocol

end Savi.ProtocolStore
