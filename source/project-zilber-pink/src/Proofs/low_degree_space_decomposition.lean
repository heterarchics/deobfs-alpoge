module
public import Proofs.teichmuller_rep_linear_map

@[expose] public section
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.low_degree_basis_decomposition
open probabilistic_independence_bounds
variable {p m : ℕ} {ι : ℕ ↪ ℕ} {g : transfer_structure_congruence p m} {d : ℕ} {a : localization_at_prime_derivation_existence_localization p m}

private def teichmuller_rep_linear_map (ι : ℕ ↪ ℕ) (ω : saturation_set) : localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) where
  toFun a := theta_specialization ι a ω
  map_add' a b := congrFun (binary_form_additive ι a b) ω
  map_smul' c a := congrFun (eval_smul_probabilistic_independence_bounds_3 ι c a) ω

theorem low_iff_vanishing_above_degree : a ∈ low p m d ↔ ∀ l, d ≤ l → a l = 0 := by
  simp only [low, Finsupp.mem_supported', Set.mem_Iio, not_lt]

theorem low_element_decomposition (h : a ∈ low p m d) : a = ∑ l : Fin d, a l • single_finsupp_probabilistic_independence_bounds l := by
  ext k
  rw [Finsupp.finsetSum_apply]
  simp only [single_finsupp_probabilistic_independence_bounds, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [Fin.sum_univ_eq_sum_range (fun l => if l = k then a l else 0), Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · exact low_iff_vanishing_above_degree.1 h k (by simpa using hk)

private theorem low_indexed_by_g (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) (l : Fin d) : probabilistic_independence_bounds.apply_group_element_at_index g l ∈ low p m d :=
  low_iff_vanishing_above_degree.2 fun k hk => Finsupp.notMem_support_iff.1 fun hm => by
    have := Finset.mem_range.1 (hg.2 l l.2 hm)
    omega

theorem expand_symm_a_as_sum (h : g.1.symm a ∈ low p m d) :
    theta_specialization ι a = fun ω => ∑ l : Fin d, g.1.symm a l * theta_specialization ι (probabilistic_independence_bounds.apply_group_element_at_index g l) ω := by
  funext ω
  change teichmuller_rep_linear_map ι ω a = _
  conv_lhs => rw [← g.1.apply_symm_apply a, low_element_decomposition h]
  simp only [map_sum, map_smul, smul_eq_mul]
  rfl

theorem g_maps_low_to_low (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) (h : a ∈ low p m d) : g.1 a ∈ low p m d := by
  rw [low_element_decomposition h, map_sum]
  exact Submodule.sum_mem _ fun l _ => by
    rw [map_smul]
    exact Submodule.smul_mem _ _ (low_indexed_by_g hg l)

variable [Fact p.Prime]

theorem low_eq_constant_vector (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) (hg' : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g⁻¹ d) :
    low p m d = sup_of_scaled_elements g fun _ : Fin d => m + 1 := by
  ext a
  rw [mem_span_iff_divisibility fun _ => le_rfl]
  simp [← low_iff_vanishing_above_degree]
  exact ⟨g_maps_low_to_low hg', fun h => by simpa using g_maps_low_to_low hg h⟩

theorem mutual_inverse_relation (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) (hg' : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g⁻¹ d) :
    measurable_wrt (coordinate_projection_probabilistic_independence_bounds (character_set_range (p ^ (m + 1)) ι d)) (fun ω (l : Fin d) => theta_specialization ι (probabilistic_independence_bounds.apply_group_element_at_index g l) ω) ∧
    measurable_wrt (fun ω (l : Fin d) => theta_specialization ι (probabilistic_independence_bounds.apply_group_element_at_index g l) ω) (coordinate_projection_probabilistic_independence_bounds (character_set_range (p ^ (m + 1)) ι d)) := by
  refine ⟨fun ω ω' e => funext fun ⟨n, hn⟩ => ?_, fun ω ω' e => funext fun l => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hn
    have sum :=
      congrFun (expand_symm_a_as_sum (ι := ι) (a := single_finsupp_probabilistic_independence_bounds k) (low_indexed_by_g hg' ⟨k, Finset.mem_range.1 hk⟩))
    have : theta_specialization ι (single_finsupp_probabilistic_independence_bounds k : localization_at_prime_derivation_existence_localization p m) ω = theta_specialization ι (single_finsupp_probabilistic_independence_bounds k : localization_at_prime_derivation_existence_localization p m) ω' := by
      rw [sum, sum]
      exact Finset.sum_congr rfl fun l _ => congrArg (_ * ·) (congrFun e l)
    have lt : ∀ ω : saturation_set, (ω (trace_JAJA (p ^ (m + 1)) (ι k)) : ℕ) < p ^ (m + 1) := fun ω =>
      (ω _).2.trans_eq (Nat.sub_add_cancel ((Fact.out : p.Prime).two_le.trans (Nat.le_self_pow
        m.succ_ne_zero p)))
    rw [theta_specialization, single_finsupp_probabilistic_independence_bounds, eval_single_probabilistic_independence_bounds, submodule_finite_support_basis, submodule_finite_support_basis, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt ω),
      Nat.mod_eq_of_lt (lt ω')] at this
    exact Fin.ext this
  · exact eval_depends_on_finite_support ι (hg.2 l l.2) fun n hn => congrFun e ⟨n, hn⟩

theorem decomposition_of_fg_element {N : theta_function_properties_trace_identities_and_valuation_bounds p m} (h : N.FG) :
    ∃ (g : transfer_structure_congruence p m) (d : ℕ) (j : Fin d → ℕ), (∀ l, j l ≤ m + 1) ∧ N = sup_of_scaled_elements g j := by
  obtain ⟨d, hd⟩ := fg_iff_exists_le_low.1 h
  obtain ⟨g, j, -, -, hj, rfl⟩ := decomposition_below_low hd
  exact ⟨g, d, j, hj, rfl⟩

end entropy_decomposition_determinant.module_map_teichmuller.low_degree_basis_decomposition
