import Proofs.cocycle_artin_hasse

namespace bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms
open bounded_height_framework.height_bound_conjectures_2.Order

theorem prop_chain_to_u_result : prop_chain_to_u := by
  intro hW hC h_module_ext d V _ _ ε φ col hφ hb
  have h_offset_bound : ∀ v g, transport_vertex ε v (φ g) = transport_vertex ε v g := fun v g => (hφ.2 v g).1
  have hmul : ∀ v g h, minimal_poly_product ε v (g * h) = minimal_poly_product ε v g * minimal_poly_product ε (transport_vertex ε v g) h :=
    fun v g h => (((hW d V ε v).2.2.2.2 g).1 h).2
  have house_one_le_one_house_function_and_theta_polynomials : ∀ v, minimal_poly_product ε v 1 = 1 := fun v => (hW d V ε v).2.2.1
  have hgen : ∀ i v, minimal_poly_product ε v (φ (gen i)) = minimal_poly_product ε v (gen i) := by
    intro i v
    have hmem : gen i ∈ sub_2 (transport_object col i) := Subgroup.subset_closure ⟨i, by simp [transport_object], rfl⟩
    have hnot : ¬twisted_all_steps_in_complement ε (transport_object col i) v (gen i) := fun hoff =>
      ((h_module_ext d V ε (transport_object col i) v).2 (gen i) hmem hoff).1 ((hb i).2 v)
    simp only [twisted_all_steps_in_complement, not_forall, not_not] at hnot
    obtain ⟨n, hn⟩ := hnot
    have key := ((((hC d V ε).2.1 φ ε hφ).2.2 v (gen i)).1 (involution_of_finset (transport_object col i) ^ n)).mpr hn
    rw [key, map_zpow, (hb i).1, hn]
  intro v g
  have hg : g ∈ Subgroup.closure (Set.range (gen (d := d + 2))) := by
    rw [show Set.range (gen (d := d + 2)) = Set.range PresentedGroup.of from rfl,
      PresentedGroup.closure_range_of]
    exact Subgroup.mem_top g
  revert v
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hgen i
  | one => intro v; rw [map_one]
  | mul a b _ _ ha hb' =>
    intro v
    rw [map_mul, hmul, hmul, ha, h_offset_bound, hb']
  | inv a _ ha =>
    intro v
    have e1 : minimal_poly_product ε v (φ a⁻¹) * minimal_poly_product ε (transport_vertex ε v a⁻¹) a = 1 := by
      rw [← ha, ← h_offset_bound v a⁻¹, ← hmul, ← map_mul, inv_mul_cancel, map_one, house_one_le_one_house_function_and_theta_polynomials]
    have e2 : minimal_poly_product ε v a⁻¹ * minimal_poly_product ε (transport_vertex ε v a⁻¹) a = 1 := by
      rw [← hmul, inv_mul_cancel, house_one_le_one_house_function_and_theta_polynomials]
    rw [eq_inv_of_mul_eq_one_left e1, eq_inv_of_mul_eq_one_left e2]

end bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms
