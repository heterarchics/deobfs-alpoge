module
public import Proofs.strict_order_induction
import Proofs.subgroup_coset_measure
import Proofs.zmodq_baer_module

@[expose] public section
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space probabilistic_independence_bounds
variable {p m : ℕ} (ι : ℕ ↪ ℕ)

abbrev teichmuller_rep_eval (a : localization_at_prime_derivation_existence_localization p m) : product_finite_type → ZMod (p ^ (m + 1)) := submodule_x _ ι a
def teichmuller_rep_on_submodule (N : cost_structure p m) : product_finite_type → N → ZMod (p ^ (m + 1)) := fun ω a => teichmuller_rep_eval ι a.1 ω

private def teichmuller_rep_linear_map (ω : product_finite_type) : localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) where
  toFun a := teichmuller_rep_eval ι a ω
  map_add' a b := congrFun (eval_poly_add_gl2_transform_polynomials ι a b) ω
  map_smul' c a := congrFun (vandermonde_smul_C ι c a) ω

private def degree_bounded_polynomial {d : ℕ} (x : Fin d → ZMod (p ^ (m + 1))) : localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) :=
  ∑ l : Fin d, x l • Finsupp.lapply (l : ℕ)

private def teichmuller_rep_additive_map (N : cost_structure p m) (d : ℕ) : (Fin d → ZMod (p ^ (m + 1))) →+ N → ZMod (p ^ (m + 1)) :=
  .mk' (fun x a => degree_bounded_polynomial x a.1) fun x y => funext fun a => by simp [degree_bounded_polynomial, add_mul, Finset.sum_add_distrib]

variable {ι} [Fact p.Prime] {N N' : cost_structure p m} {g : transfer_structure_congruence p m} {d : ℕ} {j : Fin d → ℕ}

private theorem prime_pow_ge_two : 2 ≤ p ^ (m + 1) := (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow m.succ_ne_zero p)

private theorem teichmuller_rep_eq_iff_eqLocus {ω ω' : product_finite_type} : teichmuller_rep_on_submodule ι N ω = teichmuller_rep_on_submodule ι N ω' ↔ N ≤ (teichmuller_rep_linear_map ι ω).eqLocus (teichmuller_rep_linear_map ι ω') :=
  ⟨fun h a ha => congrFun h ⟨a, ha⟩, fun h => funext fun a => h a.2⟩

private theorem teichmuller_rep_agrees_on_low (ψ : localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1))) {a : localization_at_prime_derivation_existence_localization p m} (ha : a ∈ low p m d) :
    degree_bounded_polynomial (fun l : Fin d => ψ (single_finsupp_probabilistic_independence_bounds l)) a = ψ a := by
  rw [low, Finsupp.supported_eq_span_single] at ha
  refine LinearMap.eqOn_span' ?_ ha
  rintro _ ⟨l, hl, rfl⟩
  obtain ⟨l, rfl⟩ : ∃ l' : Fin d, (l' : ℕ) = l := ⟨⟨l, hl⟩, rfl⟩
  simp [degree_bounded_polynomial, Finsupp.single_apply, Fin.val_inj]

private theorem mem_kernel_iff_eval_eq_zero {x : Fin d → ZMod (p ^ (m + 1))} : x ∈ (teichmuller_rep_additive_map N d).ker ↔ ∀ a ∈ N, degree_bounded_polynomial x a = 0 :=
  ⟨fun h a ha => congrFun h ⟨a, ha⟩, fun h => funext fun a => h a a.2⟩

private theorem eval_map_factorization_module_map_teichmuller_2 (h : N ≤ low p m d) :
    teichmuller_rep_on_submodule ι N = teichmuller_rep_additive_map N d ∘ fun ω (l : Fin d) => coeff_in_W_of_sum_mem (p ^ (m + 1)) (ι l) ω := by
  funext ω a
  simp only [← eval_single_basis]
  exact (teichmuller_rep_agrees_on_low (teichmuller_rep_linear_map ι ω) (h a.2)).symm

private theorem kernel_of_meet_is_sup_of_kernels_module_map_teichmuller_2 (h : N ≤ low p m d) (h' : N' ≤ low p m d) :
    (teichmuller_rep_additive_map (N ⊓ N') d).ker = (teichmuller_rep_additive_map N d).ker ⊔ (teichmuller_rep_additive_map N' d).ker := by
  refine le_antisymm (fun x hx => ?_) (sup_le (fun x hx => ?_) fun x hx => ?_)
  · obtain ⟨ψ, h_psi_exists_2, h_extension_6⟩ := zmod_baer_module.zmodq_module_extension (degree_bounded_polynomial x) (mem_kernel_iff_eval_eq_zero.1 hx)
    refine AddSubgroup.mem_sup.2 ⟨x - fun l : Fin d => ψ (single_finsupp_probabilistic_independence_bounds l), ?_, fun l => ψ (single_finsupp_probabilistic_independence_bounds l), ?_, sub_add_cancel _ _⟩
    · exact (teichmuller_rep_additive_map N d).sub_mem_ker_iff.2 (funext fun a => ((teichmuller_rep_agrees_on_low ψ (h a.2)).trans (h_psi_exists_2 a a.2)).symm)
    · exact mem_kernel_iff_eval_eq_zero.2 fun a ha => (teichmuller_rep_agrees_on_low ψ (h' ha)).trans (h_extension_6 a ha)
  · exact mem_kernel_iff_eval_eq_zero.2 fun a ha => mem_kernel_iff_eval_eq_zero.1 hx a ha.1
  · exact mem_kernel_iff_eval_eq_zero.2 fun a ha => mem_kernel_iff_eval_eq_zero.1 hx a ha.2

private theorem mul_pow_iff_truncation_eq {i : ℕ} (hi : i ≤ m + 1) (x y : ZMod (p ^ (m + 1))) :
    (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * x = (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * y ↔
      valuation_reduced_set p i x = valuation_reduced_set p i y := by
  have split : p ^ (m + 1) = p ^ (m + 1 - i) * p ^ i := by rw [← pow_add, Nat.sub_add_cancel hi]
  have cast : ∀ z : ZMod (p ^ (m + 1)),
      (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * z = (p ^ (m + 1 - i) * z.val : ℕ) := fun z => by simp
  rw [cast, cast, valuation_reduced_set, valuation_reduced_set, ZMod.natCast_eq_natCast_iff, ZMod.natCast_eq_natCast_iff]
  nth_rw 1 [split]
  exact Nat.ModEq.mul_left_cancel_iff' (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

private theorem eval_composed_iff_truncation_eq (hj : ∀ l, j l ≤ m + 1) {ω ω' : product_finite_type} : teichmuller_rep_on_submodule ι (const_map_witt_vector_valuation_filtration_2 g j) ω = teichmuller_rep_on_submodule ι (const_map_witt_vector_valuation_filtration_2 g j) ω' ↔
    ∀ l, valuation_reduced_set p (j l) (teichmuller_rep_eval ι (probabilistic_independence_bounds.derivation_wronskian_property_transfer g l) ω) = valuation_reduced_set p (j l) (teichmuller_rep_eval ι (probabilistic_independence_bounds.derivation_wronskian_property_transfer g l) ω') := by
  rw [teichmuller_rep_eq_iff_eqLocus, const_map_witt_vector_valuation_filtration_2, iSup_le_iff]
  refine forall_congr' fun l => ?_
  rw [span_scaled_element, Submodule.span_singleton_le_iff_mem, LinearMap.mem_eqLocus, LinearMap.map_smul, LinearMap.map_smul]
  exact mul_pow_iff_truncation_eq (hj l) _ _

theorem coordinate_eval_is_measurable (g : transfer_structure_congruence p m) (d : ℕ) : uniform_random_variable fun ω (l : Fin d) => teichmuller_rep_eval ι (probabilistic_independence_bounds.derivation_wronskian_property_transfer g l) ω := by
  convert (well_behaved_via_embedding (prime_pow_ge_two (p := p) (m := m)) (Fin.valEmbedding.trans ι)).loc_rename (sq_2 _ ι g) using 1
  funext ω l
  rw [teichmuller_rep_eval, probabilistic_independence_bounds.derivation_wronskian_property_transfer, ← renaming_hom_commutes_with_eval ι prime_pow_ge_two, eval_single_basis]
  rfl
theorem single_eval_is_measurable {a : localization_at_prime_derivation_existence_localization p m} (h : is_initial_value a) : uniform_random_variable (teichmuller_rep_eval ι a) := by
  obtain ⟨g, rfl⟩ := h
  exact (indep_pi_family_iff.1 (coordinate_eval_is_measurable g 1)).1 0
theorem eval_depends_on_finite_set (h : N ≤ low p m d) : DependsOn (teichmuller_rep_on_submodule ι N) (variable_set_upto_n (p ^ (m + 1)) ι d : Set pair_index_type_entropy_decomposition_determinant) :=
  fun _ _ agree => funext fun a => eval_depends_on_finite_vars ι (fun _ hl => Finset.mem_range.2 (h a.2 hl)) agree
theorem eval_monotone_in_N (h : N ≤ N') : measurable_wrt (teichmuller_rep_on_submodule ι N) (teichmuller_rep_on_submodule ι N') :=
  fun _ _ e => teichmuller_rep_eq_iff_eqLocus.2 (h.trans (teichmuller_rep_eq_iff_eqLocus.1 e))
theorem eval_and_truncation_mutually_determine (hj : ∀ l, j l ≤ m + 1) :
    measurable_wrt (teichmuller_rep_on_submodule ι (const_map_witt_vector_valuation_filtration_2 g j)) (fun ω (l : Fin d) => valuation_reduced_set p (j l) (teichmuller_rep_eval ι (probabilistic_independence_bounds.derivation_wronskian_property_transfer g l) ω)) ∧
    measurable_wrt (fun ω (l : Fin d) => valuation_reduced_set p (j l) (teichmuller_rep_eval ι (probabilistic_independence_bounds.derivation_wronskian_property_transfer g l) ω)) (teichmuller_rep_on_submodule ι (const_map_witt_vector_valuation_filtration_2 g j)) :=
  ⟨fun _ _ e => (eval_composed_iff_truncation_eq hj).2 (congrFun e), fun _ _ e => funext ((eval_composed_iff_truncation_eq hj).1 e)⟩
theorem eval_of_composed_map_eq (g : transfer_structure_congruence p m) (a : localization_at_prime_derivation_existence_localization p m) : loc_rename (sq_2 _ ι g) (teichmuller_rep_eval ι a) = teichmuller_rep_eval ι (g.1 a) := renaming_hom_commutes_with_eval ι prime_pow_ge_two g a
theorem eval_meet_property (h : N.FG) (h' : N'.FG) : conditionally_independent (teichmuller_rep_on_submodule ι N) (teichmuller_rep_on_submodule ι N') (teichmuller_rep_on_submodule ι (N ⊓ N')) := by
  obtain ⟨d, hd⟩ := fg_iff_bounded_support.1 (h.sup h')
  obtain ⟨h_sup_le, h_right_2⟩ := sup_le_iff.1 hd
  rw [eval_map_factorization_module_map_teichmuller_2 h_sup_le, eval_map_factorization_module_map_teichmuller_2 h_right_2, eval_map_factorization_module_map_teichmuller_2 (inf_le_left.trans h_sup_le)]
  exact zmod_baer_module.kernel_composition_property (well_behaved_via_embedding prime_pow_ge_two (Fin.valEmbedding.trans ι)) _ _ _ (kernel_of_meet_is_sup_of_kernels_module_map_teichmuller_2 h_sup_le h_right_2)

end entropy_decomposition_determinant.module_map_teichmuller
