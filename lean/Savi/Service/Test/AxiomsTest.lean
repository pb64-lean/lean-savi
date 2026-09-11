import Savi.Service.Encoding
import Savi.Service.Calls
import Savi.Service.Http
import Test.AxiomCheck

/-!
Axiom check of `Savi.Service`: every public theorem of the layer is
enumerated here by name, and the check fails unless each depends on no axiom
outside `propext`, `Classical.choice` and `Quot.sound` and unless every
public theorem of the layer is enumerated. The dispatch, the binding and the
test modules of the layer hold no theorem.
-/

axiom_check "Savi.Service" theorems [
  Savi.Service.error_roundtrip,
  Savi.Service.Json.getObjVal?_bind_mkObj,
  Savi.Service.Json.getObjVal?_mkObj_single_ne,
  Savi.Service.Json.getObjVal?_mkObj_single,
  Savi.Service.Json.bool_roundtrip,
  Savi.Service.Json.string_roundtrip,
  Savi.Service.Json.encodeString_ne_null,
  Savi.Service.Json.encodeRat_ne_null,
  Savi.Service.Json.ticket_roundtrip,
  Savi.Service.Json.arm_roundtrip,
  Savi.Service.Json.encodeArm_ne_null,
  Savi.Service.Json.studyId_roundtrip,
  Savi.Service.Json.unitId_roundtrip,
  Savi.Service.Json.evaluationId_roundtrip,
  Savi.Service.Json.encodeEvaluationId_ne_null,
  Savi.Service.Json.status_roundtrip,
  Savi.Service.Json.attribute_roundtrip,
  Savi.Service.Json.enrollmentData_roundtrip,
  Savi.Service.Json.enrollment_roundtrip,
  Savi.Service.Json.verdict_roundtrip,
  Savi.Service.Json.decision_roundtrip,
  Savi.Service.Json.evaluation_roundtrip,
  Savi.Service.Json.study_roundtrip,
  Savi.Service.Json.score_roundtrip,
  Savi.Service.Json.admission_roundtrip,
  Savi.Service.Json.exclusion_roundtrip,
  Savi.Service.Json.studyView_roundtrip,
  Savi.Service.call_name_roundtrip,
  Savi.Service.registerRequest_roundtrip,
  Savi.Service.enrollRequest_roundtrip,
  Savi.Service.scoreRequest_roundtrip,
  Savi.Service.admitRequest_roundtrip,
  Savi.Service.evaluateRequest_roundtrip,
  Savi.Service.resumeRequest_roundtrip,
  Savi.Service.readRequest_roundtrip,
  Savi.Service.registerResponse_roundtrip,
  Savi.Service.enrollResponse_roundtrip,
  Savi.Service.scoreResponse_roundtrip,
  Savi.Service.admitResponse_roundtrip,
  Savi.Service.evaluateResponse_roundtrip,
  Savi.Service.resumeResponse_roundtrip,
  Savi.Service.readResponse_roundtrip,
  Savi.Service.request_ofCall_untagged,
  Savi.Service.request_roundtrip,
  Savi.Service.response_roundtrip
]

def main : IO UInt32 := do
  IO.println "PASS: axiom check of Savi.Service"
  return 0
