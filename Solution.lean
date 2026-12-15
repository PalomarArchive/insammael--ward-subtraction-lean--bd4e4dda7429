module
public import WS2Full

public section
namespace WS2Full

theorem checked_ward : WardCaseIIStatement := Hand.ward_case_II_unified

namespace Paper

theorem checked_distance : Distance11 := ws2_distance

theorem checked_choice : Choice12 := ws2_choice

theorem checked_slices : SlicesAll := ws2_slices

theorem checked_edge_limit : ∀ plus, Near (values (fun n => n + 2) (edgeP plus)) (constQ (8/25)) := ws2_edge_limit

theorem checked_limits : Limits55 := ws2_limits

end Paper
end WS2Full
