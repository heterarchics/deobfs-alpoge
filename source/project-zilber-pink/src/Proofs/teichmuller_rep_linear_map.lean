module
public import Proofs.teichmuller_induction_steps
import Proofs.coset_index_formula
import Proofs.baer_criterion_zmod

@[expose] public section
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space probabilistic_independence_bounds
variable {p m : ℕ} (ι : ℕ ↪ ℕ)

abbrev theta_specialization (a : localization_at_prime_derivation_existence_localization p m) : saturation_set → ZMod (p ^ (m + 1)) := four_point_cayley_matrix _ ι a
def teichmuller_rep_on_submodule (N : theta_function_properties_trace_identities_and_valuation_bounds p m) : saturation_set → N → ZMod (p ^ (m + 1)) := fun ω a => theta_specialization ι a.1 ω

private def teichmuller_rep_linear_map (ω : saturation_set) : localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) where
  toFun a := theta_specialization ι a ω
  map_add' a b := congrFun (binary_form_additive ι a b) ω
  map_smul' c a := congrFun (eval_smul_probabilistic_independence_bounds_3 ι c a) ω

private def diophantine_bound_from_approximation_properties {d : ℕ} (x : Fin d → ZMod (p ^ (m + 1))) :
    localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) :=
  ∑ l : Fin d, x l • Finsupp.lapply (l : ℕ)

private def additive_map_from_coefficients (N : theta_function_properties_trace_identities_and_valuation_bounds p m) (d : ℕ) :
    (Fin d → ZMod (p ^ (m + 1))) →+ N → ZMod (p ^ (m + 1)) :=
  .mk' (fun x a => diophantine_bound_from_approximation_properties x a.1) fun x y => funext fun a => by
    simp [diophantine_bound_from_approximation_properties, add_mul, Finset.sum_add_distrib]

variable {ι} [Fact p.Prime] {N N' : theta_function_properties_trace_identities_and_valuation_bounds p m} {g : transfer_structure_congruence p m} {d : ℕ} {j : Fin d → ℕ}

private theorem two_le_p_pow_succ_scaled_grid_lattice_3 : 2 ≤ p ^ (m + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow m.succ_ne_zero p)

private theorem eq_locus_characterization {ω ω' : saturation_set} :
    teichmuller_rep_on_submodule ι N ω = teichmuller_rep_on_submodule ι N ω' ↔ N ≤ (teichmuller_rep_linear_map ι ω).eqLocus (teichmuller_rep_linear_map ι ω') :=
  ⟨fun h a ha => congrFun h ⟨a, ha⟩,
    fun h => funext fun a => LinearMap.mem_eqLocus.1 (h a.2)⟩

private theorem linear_map_preserves_low_eval (ψ : localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1))) {a : localization_at_prime_derivation_existence_localization p m}
    (ha : a ∈ low p m d) : diophantine_bound_from_approximation_properties (fun l : Fin d => ψ (single_finsupp_probabilistic_independence_bounds l)) a = ψ a := by
  rw [low, Finsupp.supported_eq_span_single] at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    rw [diophantine_bound_from_approximation_properties, LinearMap.sum_apply, Finset.sum_eq_single (⟨i, hi⟩ : Fin d)]
    · simp [single_finsupp_probabilistic_independence_bounds]
    · intro l _ hl
      simp [show i ≠ l from fun e => hl (Fin.ext e.symm)]
    · simp
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

private theorem kernel_membership_iff_vanishing_module_map_teichmuller {x : Fin d → ZMod (p ^ (m + 1))} :
    x ∈ (additive_map_from_coefficients N d).ker ↔ ∀ a ∈ N, diophantine_bound_from_approximation_properties x a = 0 := by
  simp [AddMonoidHom.mem_ker, additive_map_from_coefficients, funext_iff]

private theorem eval_map_factorization_module_map_teichmuller_3 (h : N ≤ low p m d) :
    teichmuller_rep_on_submodule ι N = additive_map_from_coefficients N d ∘ fun ω (l : Fin d) => submodule_finite_support_basis (p ^ (m + 1)) (ι l) ω := by
  funext ω a
  refine (linear_map_preserves_low_eval (teichmuller_rep_linear_map ι ω) (h a.2)).symm.trans ?_
  exact congrArg (fun x => diophantine_bound_from_approximation_properties x a.1) (funext fun l => congrFun (eval_single_probabilistic_independence_bounds ι l) ω)

private theorem kernel_of_meet_is_sup_of_kernels_module_map_teichmuller_3 (h : N ≤ low p m d) (h' : N' ≤ low p m d) :
    (additive_map_from_coefficients (N ⊓ N') d).ker = (additive_map_from_coefficients N d).ker ⊔ (additive_map_from_coefficients N' d).ker := by
  refine le_antisymm (fun x hx => ?_) (sup_le (fun x hx => kernel_membership_iff_vanishing_module_map_teichmuller.2 fun a ha =>
    kernel_membership_iff_vanishing_module_map_teichmuller.1 hx a ha.1) fun x hx => kernel_membership_iff_vanishing_module_map_teichmuller.2 fun a ha => kernel_membership_iff_vanishing_module_map_teichmuller.1 hx a ha.2)
  obtain ⟨ψ, hN, hN'⟩ := zmod_baer_module.nonzero_element_has_nonvanishing_functional (diophantine_bound_from_approximation_properties x) (kernel_membership_iff_vanishing_module_map_teichmuller.1 hx)
  have hy : _ ∈ (additive_map_from_coefficients N' d).ker :=
    kernel_membership_iff_vanishing_module_map_teichmuller.2 fun a ha => (linear_map_preserves_low_eval ψ (h' ha)).trans (hN' a ha)
  have hxy : x - (fun l : Fin d => ψ (single_finsupp_probabilistic_independence_bounds l)) ∈ (additive_map_from_coefficients N d).ker := by
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
    funext a
    exact (hN a a.2).symm.trans (linear_map_preserves_low_eval ψ (h a.2)).symm
  simpa using AddSubgroup.add_mem_sup hxy hy

private theorem p_pow_mul_eq_iff_truncation_eq {i : ℕ} (hi : i ≤ m + 1) (x y : ZMod (p ^ (m + 1))) :
    (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * x = (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * y ↔
      truncated_composition_in_kernel p i x = truncated_composition_in_kernel p i y := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y]
  rw [← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul, truncated_composition_in_kernel, truncated_composition_in_kernel, ZMod.natCast_eq_natCast_iff,
    ZMod.natCast_eq_natCast_iff]
  have h := Nat.ModEq.mul_left_cancel_iff' (a := x.val) (b := y.val) (m := p ^ i)
    (pow_ne_zero (m + 1 - i) (Fact.out : p.Prime).ne_zero)
  rwa [← pow_add, Nat.sub_add_cancel hi] at h

private theorem eval_map_equality_iff_truncation_equality (hj : ∀ l, j l ≤ m + 1) {ω ω' : saturation_set} :
    teichmuller_rep_on_submodule ι (sup_of_scaled_elements g j) ω = teichmuller_rep_on_submodule ι (sup_of_scaled_elements g j) ω' ↔
      ∀ l, truncated_composition_in_kernel p (j l) (theta_specialization ι (probabilistic_independence_bounds.apply_group_element_at_index g l) ω) =
        truncated_composition_in_kernel p (j l) (theta_specialization ι (probabilistic_independence_bounds.apply_group_element_at_index g l) ω') := by
  rw [eq_locus_characterization, sup_of_scaled_elements, iSup_le_iff]
  refine forall_congr' fun l => ?_
  rw [height_inv_real_le_two, Submodule.span_singleton_le_iff_mem, LinearMap.mem_eqLocus, map_smul, map_smul]
  exact p_pow_mul_eq_iff_truncation_eq (hj l) _ _

theorem coordinate_map_commutes_with_g (g : transfer_structure_congruence p m) (a : localization_at_prime_derivation_existence_localization p m) : loc_action (t_pow_r_eq _ ι g) (theta_specialization ι a) = theta_specialization ι (g.1 a) :=
  renaming_hom_eval ι two_le_p_pow_succ_scaled_grid_lattice_3 g a

theorem coordinate_expansion_is_polynomial (g : transfer_structure_congruence p m) (d : ℕ) :
    proper_analytic_action_data fun ω (l : Fin d) => theta_specialization ι (probabilistic_independence_bounds.apply_group_element_at_index g l) ω := by
  convert (slice_preserves_validity (q := p ^ (m + 1)) two_le_p_pow_succ_scaled_grid_lattice_3 (Fin.valEmbedding.trans ι : Fin d ↪ ℕ)).loc_action
    (t_pow_r_eq _ ι g) using 1
  funext ω l
  rw [theta_specialization, probabilistic_independence_bounds.apply_group_element_at_index, ← renaming_hom_eval ι two_le_p_pow_succ_scaled_grid_lattice_3]
  exact congrFun (eval_single_probabilistic_independence_bounds ι l) _

theorem coordinate_of_element_is_polynomial {a : localization_at_prime_derivation_existence_localization p m} (h : is_initial_value a) : proper_analytic_action_data (theta_specialization ι a) := by
  obtain ⟨g, rfl⟩ := h
  exact (indep_pi_iff.1 (coordinate_expansion_is_polynomial g 1)).1 0

theorem eval_map_depends_on_coordinates (h : N ≤ low p m d) :
    DependsOn (teichmuller_rep_on_submodule ι N) (character_set_range (p ^ (m + 1)) ι d : Set pair_index_type_entropy_decomposition_determinant) := by
  intro ω ω' agree
  rw [eval_map_factorization_module_map_teichmuller_3 h]
  refine congrArg (additive_map_from_coefficients N d) (funext fun l => ?_)
  simp only [submodule_finite_support_basis, agree _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 l.2))]

theorem eval_map_monotone_in_submodule (h : N ≤ N') : measurable_wrt (teichmuller_rep_on_submodule ι N) (teichmuller_rep_on_submodule ι N') :=
  fun _ _ e => eq_locus_characterization.2 (h.trans (eq_locus_characterization.1 e))

theorem eval_map_equivalent_to_truncation_map (hj : ∀ l, j l ≤ m + 1) :
    measurable_wrt (teichmuller_rep_on_submodule ι (sup_of_scaled_elements g j)) (fun ω (l : Fin d) => truncated_composition_in_kernel p (j l) (theta_specialization ι (probabilistic_independence_bounds.apply_group_element_at_index g l) ω)) ∧
    measurable_wrt (fun ω (l : Fin d) => truncated_composition_in_kernel p (j l) (theta_specialization ι (probabilistic_independence_bounds.apply_group_element_at_index g l) ω)) (teichmuller_rep_on_submodule ι (sup_of_scaled_elements g j)) :=
  ⟨fun _ _ e => (eval_map_equality_iff_truncation_equality hj).2 (congrFun e),
    fun _ _ e => funext ((eval_map_equality_iff_truncation_equality hj).1 e)⟩

private theorem fg_implies_bounded_in_low (h : N.FG) : ∃ d, N ≤ low p m d := by
  obtain ⟨s, rfl⟩ := h
  refine ⟨s.sup (·.support.sup id) + 1, Submodule.span_le.2 fun a ha l hl => ?_⟩
  exact Nat.lt_add_one_of_le
    ((Finset.le_sup (f := id) hl).trans (Finset.le_sup (f := (·.support.sup id)) ha))

theorem eval_map_meet_property (h : N.FG) (h' : N'.FG) :
    conditionally_independent (teichmuller_rep_on_submodule ι N) (teichmuller_rep_on_submodule ι N') (teichmuller_rep_on_submodule ι (N ⊓ N')) := by
  obtain ⟨d, hd⟩ := fg_implies_bounded_in_low (h.sup h')
  obtain ⟨hN, hN'⟩ := sup_le_iff.1 hd
  rw [eval_map_factorization_module_map_teichmuller_3 hN, eval_map_factorization_module_map_teichmuller_3 hN', eval_map_factorization_module_map_teichmuller_3 (inf_le_left.trans hN)]
  exact zmod_baer_module.kernel_coprime_preservation (slice_preserves_validity two_le_p_pow_succ_scaled_grid_lattice_3 (Fin.valEmbedding.trans ι)) _ _ _
    (kernel_of_meet_is_sup_of_kernels_module_map_teichmuller_3 hN hN')

end entropy_decomposition_determinant.module_map_teichmuller
