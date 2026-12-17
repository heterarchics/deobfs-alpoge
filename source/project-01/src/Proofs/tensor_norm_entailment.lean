module

public import Proofs.flat_energy_exponential
public import Proofs.lattice_hom_norm_duality
import Proofs.tagged_matrix_limit_convergence
import Proofs.tag_scaling_identities

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

variable {A B ι κ : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat)

namespace weighted_family
section
set_option linter.unusedSectionVars false
theorem norm_nonneg_tensor_product_filtration (e : weighted_family A) : 0 ≤ e.nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz := Real.iSup_nonneg fun _ => norm_nonneg _
theorem component_norm_le_norm (e : weighted_family A) (l) : ‖e.d l‖ ≤ e.nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz :=
  le_ciSup (f := fun l => ‖e.d l‖) (Finite.bddAbove_range _) l
theorem mul_norm_eq_max (e : weighted_family A) (e' : weighted_family B) : (e.mul e').nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz = max e.nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz e'.nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz := by
  refine le_antisymm (Real.iSup_le ?_ (le_max_of_le_left e.norm_nonneg_tensor_product_filtration)) (max_le ?_ ?_)
  · rintro (l | l)
    exacts [le_max_of_le_left (e.component_norm_le_norm l), le_max_of_le_right (e'.component_norm_le_norm l)]
  · exact Real.iSup_le (fun l => (e.mul e').component_norm_le_norm (.inl l)) (norm_nonneg_tensor_product_filtration _)
  · exact Real.iSup_le (fun l => (e.mul e').component_norm_le_norm (.inr l)) (norm_nonneg_tensor_product_filtration _)
theorem pi_type_norm_le_sum {P : Type} [Fintype P] {A : P → Type} (e : ∀ p, weighted_family (A p)) : (Sub_prod e).nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz ≤ ∑ p, (e p).nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz := by
  have h0 (p) : 0 ≤ (e p).nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz := Real.iSup_nonneg fun _ => norm_nonneg _
  refine Real.iSup_le (fun l => le_trans ?_ (single_le_sum (fun p _ => h0 p) (mem_univ l.1)))
    (sum_nonneg fun p _ => h0 p)
  exact le_ciSup (f := fun l' => ‖(e l.1).d l'‖) (Finite.bddAbove_range _) l.2
theorem scalar_mul_norm (e : weighted_family A) {t : ℝ} (ht : 0 ≤ t) : (e.loc_scale t).nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz = t * e.nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz :=
  Eq.symm ((Real.mul_iSup_of_nonneg ht _).trans (iSup_congr fun l => (norm_smul_of_nonneg ht (e.d l)).symm))
theorem neg_norm_eq_norm (e : weighted_family A) : e.swap_2.nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz = e.nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz :=
  iSup_congr fun l => show ‖negate_second_coord (e.d l)‖ = ‖e.d l‖ by simp [negate_second_coord, EuclideanSpace.norm_eq]
omit [Fintype A] in
theorem structure_dominance_transitive_closure.Le_refl (e : weighted_family A) : e.structure_dominance_transitive_closure e := Relation.ReflTransGen.refl
omit [Fintype A] in
theorem structure_dominance_transitive_closure.trans {e e' e'' : weighted_family A} (h : e.structure_dominance_transitive_closure e') (h' : e'.structure_dominance_transitive_closure e'') : e.structure_dominance_transitive_closure e'' := Relation.ReflTransGen.trans h h'
theorem structure_dominance_transitive_closure.entailment_intro {e e' : weighted_family A} (h : e'.L → e.L) (hd : ∀ l, e'.d l = e.d (h l))
    (hn : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l) (f : ∀ l, e.X l → ℚ) (r : ∀ l, e.X (h l) → e'.X l)
    (hT : ∀ ω z, e.T ω z = (∏ l, f l (z l)) * e'.T ω fun l => r l (z (h l)))
    (hw : ∀ ω z, e.T ω z ≠ 0 → e.step_integral z ≤ e'.step_integral fun l => r l (z (h l))) : e.structure_dominance_transitive_closure e' :=
  (Loc.Loc_criterion_via_factorization _ (fun l _ _ hx => congrArg (r l) (hx (h l) (hd l).symm)) _
    (kernel_submonoid_finprod_closed _ fun l _ => kernel_well_defined_on_fiber.mem_2 (z := e.d l) fun _ _ _ _ hx _ => congrArg (f l) (hx l rfl)) hT hw).mapped_sub hn
theorem structure_dominance_transitive_closure.reindex_T {e e' : weighted_family A} (h : e.structure_dominance_transitive_closure e') (f : B → A) : (e.reindex_T f).structure_dominance_transitive_closure (e'.reindex_T f) :=
  h.lift (weighted_family.reindex_T · f) fun _ _ ho hl => ⟨ho, hl.reindex_T f⟩
theorem structure_dominance_transitive_closure.up {e e' : weighted_family A} (h : e.structure_dominance_transitive_closure e') {c c' : ℝ} (hc : c ≤ c') : (e.up c).structure_dominance_transitive_closure (e'.up c') :=
  (h.lift (weighted_family.up · c) fun _ _ ho hl => ⟨ho, hl.up le_rfl⟩).trans (((Loc.Le_refl e').up hc).mapped_sub (auxiliary_data_spectral_sl2_analytic.Le_refl e'))
theorem structure_dominance_transitive_closure.mul {e e' : weighted_family A} {f f' : weighted_family B} (h : e.structure_dominance_transitive_closure e') (h' : f.structure_dominance_transitive_closure f') : (e.mul f).structure_dominance_transitive_closure (e'.mul f') :=
  (h.lift (weighted_family.mul · f) fun _ _ ho hl => ⟨ho.mul (auxiliary_data_spectral_sl2_analytic.Le_refl f), hl.mul (Loc.Le_refl f)⟩).trans
    (h'.lift e'.mul fun _ _ ho hl => ⟨(auxiliary_data_spectral_sl2_analytic.Le_refl e').mul ho, (Loc.Le_refl e').mul hl⟩)
theorem structure_dominance_transitive_closure.swap_2 {e e' : weighted_family A} (h : e.structure_dominance_transitive_closure e') : e.swap_2.structure_dominance_transitive_closure e'.swap_2 :=
  h.lift weighted_family.swap_2 fun _ _ ho hl => ⟨fun l => (ho l).imp (fun h => (congrArg negate_second_coord h).trans negate_second_coord_zero_is_zero)
    fun ⟨l', h⟩ => ⟨l', congrArg negate_second_coord h⟩, hl.swap_2⟩
theorem structure_dominance_transitive_closure.loc_scale {e e' : weighted_family A} (h : e.structure_dominance_transitive_closure e') {t : ℝ} (ht : 0 ≤ t) : (e.loc_scale t).structure_dominance_transitive_closure (e'.loc_scale t) :=
  h.lift (weighted_family.loc_scale · t) fun _ _ ho hl => ⟨fun l => (ho l).imp (fun h => (congrArg (t • ·) h).trans (smul_zero t))
    fun ⟨l', h⟩ => ⟨l', congrArg (t • ·) h⟩, hl.loc_scale ht⟩

private theorem trivial_entailment_implies_well_behaved (e : weighted_family A) (hd : ∀ l, e.d l = 0) (hw : ∀ x, e.step_integral x = 0) (φ : (∀ l, e.X l) ≃ A)
    (hT : ∀ ω x, e.T ω x = chi_extended (φ x = ω)) : e.multivariate_polynomial_data_witt_vector_valuation_filtration_3 := by
  have hp (ω : A) (z) : (delta_family A).T ω z = chi_extended (z () = ω) := (prop_indicator_mul_c 1).trans (mul_one _)
  have hp' (z) : (delta_family A).step_integral z = 0 := (add_zero _).trans sum_const_zero
  constructor
  · exact (Loc.Loc_criterion_via_factorization (e' := delta_family A) (fun x _ => φ x) (fun _ _ _ h => congrArg φ (funext fun l => h l (hd l)))
      (fun _ => 1) (constant_mem_kernel_submonoid 1) (fun ω x => (hT ω x).trans ((one_mul _).trans (hp ω fun _ => φ x)).symm)
      fun _ x _ => ((hw x).trans (hp' _).symm).le).mapped_sub fun l => Or.inl (hd l)
  · exact (Loc.Loc_criterion_via_factorization (e := delta_family A) (fun x => φ.symm (x ())) (fun l _ _ h => by rw [h () (hd l).symm])
      (fun _ => 1) (constant_mem_kernel_submonoid 1) (fun ω x => by rw [hT, one_mul, φ.apply_symm_apply (x ())]; exact hp ω x)
      fun _ x _ => by rw [hw, hp']).mapped_sub fun _ => Or.inl rfl

theorem canonical_mul_well_behaved : ((delta_family A).mul (delta_family B)).multivariate_polynomial_data_witt_vector_valuation_filtration_3 := by
  refine trivial_entailment_implies_well_behaved _ (by rintro (l | l) <;> rfl) (fun x => (mul_expectation ..).trans (by simp [step_integral, delta_family]))
    ⟨fun x => (x (.inl ()), x (.inr ())), fun p => Sum.rec (fun _ => p.1) fun _ => p.2,
      fun x => funext (by rintro (l | l) <;> rfl), fun _ => rfl⟩ fun ω x => ?_
  refine (congrArg₂ (· * ·) (prop_indicator_mul_c 1) (prop_indicator_mul_c 1)).trans ?_
  rw [mul_one, mul_one, ← prop_indicator_and_mul]
  exact congrArg chi_extended (propext ⟨fun h => Prod.ext h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩)
theorem dependent_product_well_behaved {P : Type} [Fintype P] [DecidableEq P] (A : P → Type) [∀ p, Fintype (A p)] :
    (Sub_prod fun p => delta_family (A p)).multivariate_polynomial_data_witt_vector_valuation_filtration_3 := by
  refine trivial_entailment_implies_well_behaved _ (fun _ => rfl) (fun x => (pi_expectation ..).trans (by simp [step_integral, delta_family]))
    ⟨fun x p => x ⟨p, ()⟩, fun ω l => ω l.1, fun _ => rfl, fun _ => rfl⟩ fun ω x => ?_
  refine (prod_congr rfl fun p _ => (prop_indicator_mul_c 1).trans (mul_one _)).trans ((prop_indicator_forall_prod _).symm.trans ?_)
  exact congrArg chi_extended (propext funext_iff.symm)
theorem canonical_well_behaved : (delta_family A).swap_2.multivariate_polynomial_data_witt_vector_valuation_filtration_3 :=
  trivial_entailment_implies_well_behaved _ (fun _ => negate_second_coord_zero_is_zero) (fun _ => (add_zero _).trans sum_const_zero) (Equiv.funUnique Unit A)
    fun _ _ => (prop_indicator_mul_c 1).trans (mul_one _)
theorem canonical_scale_well_behaved (t : ℝ) : ((delta_family A).loc_scale t).multivariate_polynomial_data_witt_vector_valuation_filtration_3 :=
  trivial_entailment_implies_well_behaved _ (fun _ => smul_zero t) (fun _ => (scale_expectation ..).trans (by simp [step_integral, delta_family]))
    (Equiv.funUnique Unit A) fun _ _ => (prop_indicator_mul_c 1).trans (mul_one _)
end
end weighted_family

theorem entailment_congruence_indexed_norm_entropy_fiber_2 {s : ℝ} {t t' u u' : weighted_family A} (h : t.structure_dominance_transitive_closure t') (h' : u.structure_dominance_transitive_closure u') : (computable_pair_computable_function_closure_5_2 s t u).structure_dominance_transitive_closure (computable_pair_computable_function_closure_5_2 s t' u') :=
  (preserved_under_inputs h h' _).up _
theorem entailment_congruence_indexed_norm_entropy_fiber_3 {s : ℝ} {b b' : κ → weighted_family A} {a a' : ι → weighted_family A} (h : ∀ k, (b k).structure_dominance_transitive_closure (b' k))
    (h' : ∀ i, (a i).structure_dominance_transitive_closure (a' i)) (m : Matrix κ ι ℚ) : (onepoint_action s b a m).structure_dominance_transitive_closure (onepoint_action s b' a' m) :=
  (preserved_under_inputs (weighted_family.of_pointwise_tensor_product_filtration_3 h) (weighted_family.of_pointwise_tensor_product_filtration_3 h') _).up _
theorem invariant_under_relabeling (e : B ≃ A) (s G : ℝ) (b : κ → weighted_family A) (a : ι → weighted_family A) (m : Matrix κ ι ℚ) :
    (onepoint_action s (fun k => (b k).reindex_T e) (fun i => (a i).reindex_T e) m).ex F G = (onepoint_action s b a m).ex F G := by
  classical
  refine congrArg (flat_instance_indexed_norm_entropy_fiber.ex F G) (congrArg₂ flat_instance_indexed_norm_entropy_fiber.up ?_ (by rw [Fintype.card_congr e]))
  refine invariant_under_pullback s (weighted_family.main_existence_theorem_homogeneous_approximation_4 b) (weighted_family.main_existence_theorem_homogeneous_approximation_4 a) (Prod.map id e) (Prod.map id e) fun f => ?_
  refine Fintype.sum_equiv ((Equiv.refl κ).prodCongr e) _ _ fun β =>
    Fintype.sum_equiv ((Equiv.refl ι).prodCongr e) _ _ fun α => ?_
  exact congrArg (· * _) (if_congr e.injective.eq_iff.symm rfl rfl)
theorem unit_reduces_to (s G : ℝ) (t u : weighted_family A) :
    (onepoint_action s (fun _ : Unit => t) (fun _ : Unit => u) 1).ex F G = (computable_pair_computable_function_closure_5_2 s t u).ex F G := by
  refine flat_instance_indexed_norm_entropy_fiber.morphism_ex_invariant F G ?_ ?_
  · convert single_matrix_leq_pair (s := s) (fun _ : Unit => t) (fun _ : Unit => u) () () 1
    ext
    simp
  · convert pair_leq_single_matrix (s := s) (fun _ : Unit => t) (fun _ : Unit => u) () ()
    ext
    simp
theorem ex_of_scaled_pair_eq_one [Nonempty A] {s : ℝ} (hs : 0 ≤ s) (G : ℝ) :
    (computable_pair_computable_function_closure_5_2 s (weighted_family.delta_family A) (weighted_family.delta_family A)).ex F G = 1 := by
  classical
  let y : Unit ⊕ Unit → grid_pair := Sum.elim (fun _ => 0 + !₂[0, s]) fun _ => 0
  have hT (c c' : A) : ∑ β, ∑ α, (if β = α then (1 : ℚ) else 0) * (if c = β then 1 else 0) * (if c' = α then 1 else 0) =
      if c = c' then 1 else 0 := by simp [eq_comm]
  have hU (z : Unit ⊕ Unit → A) : (flat_instance_indexed_norm_entropy_fiber.mem_and_inv_mem_implies_reduction_nonzero A y).T z = if z (.inl ()) = z (.inr ()) then 1 else 0 := by
    refine if_congr ⟨fun h => h _ _, fun h => ?_⟩ rfl rfl
    rintro (l | l) (l' | l')
    exacts [rfl, h, h.symm, rfl]
  have hw (z) : (flat_instance_indexed_norm_entropy_fiber.mem_and_inv_mem_implies_reduction_nonzero A y).step_integral z = 0 := (add_zero _).trans sum_const_zero
  have hw' (k z) : (growth_estimate s (weighted_family.delta_family A) (weighted_family.delta_family A) k).step_integral z = 0 :=
    (sum_selection_value ..).trans (by simp [weighted_family.step_integral, weighted_family.delta_family])
  have h0 : (flat_instance_indexed_norm_entropy_fiber.mem_and_inv_mem_implies_reduction_nonzero A y).T ≠ 0 := fun h =>
    one_ne_zero (((hU _).trans (ite_eq_left rfl)).symm.trans (congrFun h fun _ => Classical.arbitrary A))
  have hV : Flat.eval_subst_valuation y = s := by
    rw [length_range_invariant y ![!₂[0, s], 0] (by simp [y, Set.union_comm]), length_two_points]
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs]
  rw [computable_pair_computable_function_closure_5_2, flat_instance_indexed_norm_entropy_fiber.ex_shift_by_up, flat_instance_indexed_norm_entropy_fiber.morphism_ex_invariant F G (b := flat_instance_indexed_norm_entropy_fiber.mem_and_inv_mem_implies_reduction_nonzero A y), flat_instance_indexed_norm_entropy_fiber.ex, ite_eq_right h0, flat_instance_indexed_norm_entropy_fiber.weight_of_constant_assignment, hV, ← Real.exp_add,
    neg_div, neg_add_cancel, Real.exp_zero]
  · refine flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.entailment_intro id (fun _ => rfl) (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_)
      fun z _ => ((hw' _ z).trans (hw _).symm).le
    rw [prod_const_one, one_mul]
    exact Eq.symm ((hU _).trans (hT _ _).symm)
  · refine flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.entailment_intro id (fun _ => rfl) (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_)
      fun z _ => ((hw z).trans (hw' _ _).symm).le
    rw [prod_const_one, one_mul]
    exact (hU _).trans (hT _ _).symm
theorem ex_scaling_invariance (hF : F.diophantine_approximation_main_2) {t : ℝ} (ht : 0 < t) (s G : ℝ) (b : κ → weighted_family A) (a : ι → weighted_family A)
    (m : Matrix κ ι ℚ) : (onepoint_action (t * s) (fun k => (b k).loc_scale t) (fun i => (a i).loc_scale t) m).ex F (t * G) =
      (onepoint_action s b a m).ex F G := by
  refine Eq.trans (congrArg (flat_instance_indexed_norm_entropy_fiber.ex F (t * G)) ?_) (flat_instance_indexed_norm_entropy_fiber.scaling_entropy_invariance F hF (onepoint_action s b a m) ht)
  have h {y y' w w' c c'} (hy : y = y') (hw : w = w') (hc : c = c') :
      (onepoint_action s b a m).flat_set_fields y w c = (onepoint_action s b a m).flat_set_fields y' w' c' := by rw [hy, hw, hc]
  refine h (funext ?_) (funext ?_) ?_
  · have e : (!₂[0, t * s] : grid_pair) = t • !₂[0, s] := by
      ext i
      fin_cases i <;> simp
    rintro ((_ | l) | (_ | l))
    · exact (congrArg₂ (· + ·) (smul_zero t).symm e).trans (smul_add ..).symm
    · exact (congrArg _ e).trans (smul_add ..).symm
    · exact (smul_zero t).symm
    · rfl
  · rintro ((_ | l) | (_ | l))
    · rfl
    · exact funext fun o => o.rec (mul_zero t).symm fun _ => rfl
    · rfl
    · exact funext fun o => o.rec (mul_zero t).symm fun _ => rfl
  · change 0 + 0 + -(t * s * _) = t * (0 + 0 + -(s * _))
    ring
omit [Fintype A] in
private theorem commutes_with_indexed_norm_entropy_fiber (a : ι → weighted_family A) : (weighted_family.main_existence_theorem_homogeneous_approximation_4 a).swap_2 = weighted_family.main_existence_theorem_homogeneous_approximation_4 fun i => (a i).swap_2 := by
  simp only [weighted_family.swap_2, weighted_family.main_existence_theorem_homogeneous_approximation_4]
  congr 1
  funext o
  cases o
  exacts [weighted_family.negate_second_coord_zero_is_zero, rfl]
theorem ex_duality_transpose {F F' : Flat} (h : flat_equivalence F F') (s G : ℝ) (b : κ → weighted_family A) (a : ι → weighted_family A)
    (m : Matrix κ ι ℚ) : (onepoint_action s b a m).ex F' G =
      (onepoint_action s (fun i => (a i).swap_2) (fun k => (b k).swap_2) m.transpose).ex F G := by
  classical
  rw [onepoint_action, onepoint_action, flat_instance_indexed_norm_entropy_fiber.ex_shift_by_up, flat_instance_indexed_norm_entropy_fiber.ex_shift_by_up, flat_instance_indexed_norm_entropy_fiber.ex_equiv_flat_maps_to h, negation_identity_indexed_norm_entropy_fiber, ex_symmetry_negation, neg_neg, commutes_with_indexed_norm_entropy_fiber, commutes_with_indexed_norm_entropy_fiber]
  congr 3
  exact funext₂ fun α β => if_congr eq_comm rfl rfl
theorem ex_bounded_by_sum_of_pairs {s R G : ℝ} (hs : 0 ≤ s) (b : κ → weighted_family A) (a : ι → weighted_family A) (m : Matrix κ ι ℚ)
    (hb : ∀ k, (b k).nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz ≤ R) (ha : ∀ i, (a i).nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz ≤ R) (hR : 0 ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 < G) :
    (onepoint_action s b a m).ex F G ≤ ∑ k, ∑ i, (computable_pair_computable_function_closure_5_2 s (b k) (a i)).ex F G :=
  exponent_entrywise_bound F b a hs m hR (fun k l => ((b k).component_norm_le_norm l).trans (hb k))
    (fun i l => ((a i).component_norm_le_norm l).trans (ha i)) hG h0

variable {S C R : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]

theorem ultrafilter_limit_exists_indexed_norm_entropy_fiber_2 (𝒰 : Ultrafilter S) {s : ℝ} (hs : 0 < s) (u : C → ∀ σ, weighted_family (𝒜 σ)) (t : R → ∀ σ, weighted_family (𝒜 σ))
    (hu : vanishing_weight_condition (𝒰 : Filter S) u) (ht : vanishing_weight_condition (𝒰 : Filter S) t)
    (hb : ∀ c r, ∃ B : ℝ, ∀ᶠ σ in (𝒰 : Filter S), (computable_pair_computable_function_closure_5_2 s (t r σ) (u c σ)).ex F s ≤ B) :
    ∃ r : finite_gen_and_algebraic_trivial C R, asymptotic_convergence_condition F 𝒰 s u t r ∧ r.good_shift_structure := by
  refine tagged_matrix_limit_convergence.existence_of_r_from_matrix_bound hs hu ht (fun b a m => (ultrafilter_limit_ennreal 𝒰 fun σ => (tagged_matrix_limit_convergence.iterate_next s u t b a m σ).ex F s).toNNReal)
    fun b a m => ?_
  obtain ⟨B, hB⟩ := tagged_matrix_limit_convergence.bounded_tagged_matrix_ex hs hu ht hb b a m
  have h := ultrafilter_limit_tendsto_ultrafilter_limit_completeness 𝒰 hB
  rwa [Real.coe_toNNReal _ (ge_of_tendsto' h fun _ => flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_2 ..)]

theorem asymptotic_convergence_condition.one_2 {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, weighted_family (𝒜 σ)} {t : R → ∀ σ, weighted_family (𝒜 σ)} {r : finite_gen_and_algebraic_trivial C R}
    (h : asymptotic_convergence_condition F 𝒰 s u t r) (c : C) (k : R) :
    Tendsto (fun σ => (computable_pair_computable_function_closure_5_2 s (t k σ) (u c σ)).ex F s) 𝒰 (𝓝 (r.one_2 ⟨k, 0⟩ ⟨c, 0⟩)) :=
  (h (fun _ : Unit => ⟨k, 0⟩) (fun _ : Unit => ⟨c, 0⟩) 1).congr fun σ => by simp [unit_reduces_to, ex_exp_shift]

theorem asymptotic_convergence_condition.congr {𝒰 : Filter S} {s : ℝ} (hs : 0 < s) {u u' : C → ∀ σ, weighted_family (𝒜 σ)} {t t' : R → ∀ σ, weighted_family (𝒜 σ)}
    {r : finite_gen_and_algebraic_trivial C R} (h : asymptotic_convergence_condition F 𝒰 s u t r) (hu : ∀ c, ∀ᶠ σ in 𝒰, (u c σ).Eqv (u' c σ))
    (ht : ∀ k, ∀ᶠ σ in 𝒰, (t k σ).Eqv (t' k σ)) : asymptotic_convergence_condition F 𝒰 s u' t' r := by
  have _ := hs
  intro ι κ _ _ b a m
  refine (h b a m).congr' ?_
  filter_upwards [eventually_all.2 fun i => hu (a i).c, eventually_all.2 fun k => ht (b k).c] with σ hσ hσ'
  exact flat_instance_indexed_norm_entropy_fiber.morphism_ex_invariant F s (entailment_congruence_indexed_norm_entropy_fiber_3 (fun k => (hσ' k).1.up le_rfl) (fun i => (hσ i).1.up le_rfl) m)
    (entailment_congruence_indexed_norm_entropy_fiber_3 (fun k => (hσ' k).2.up le_rfl) (fun i => (hσ i).2.up le_rfl) m)

def Tag.Tag_map_monotone {C C' : Type} (f : C → C') : Tag C →o Tag C' := ⟨Tag.map f, fun _ _ h => ⟨congrArg f h.1, h.2⟩⟩

theorem asymptotic_convergence_condition.pull {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, weighted_family (𝒜 σ)} {t : R → ∀ σ, weighted_family (𝒜 σ)} {r : finite_gen_and_algebraic_trivial C R}
    (h : asymptotic_convergence_condition F 𝒰 s u t r) {C' R' : Type} (f : C' → C) (g : R' → R) :
    asymptotic_convergence_condition F 𝒰 s (u ∘ f) (t ∘ g) (r.pull (Tag.Tag_map_monotone f) (Tag.Tag_map_monotone g)) :=
  fun b a m => h (Tag.map g ∘ b) (Tag.map f ∘ a) m

theorem asymptotic_convergence_condition.swap_2 {F F' : Flat} (hm : flat_equivalence F F') {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, weighted_family (𝒜 σ)}
    {t : R → ∀ σ, weighted_family (𝒜 σ)} {r : finite_gen_and_algebraic_trivial C R} (h : asymptotic_convergence_condition F 𝒰 s u t r) :
    asymptotic_convergence_condition F' 𝒰 s (fun k σ => (t k σ).swap_2) (fun c σ => (u c σ).swap_2) r.swap_2 := by
  intro ι κ _ _ b a m
  rw [norm_structure_indexed_norm_entropy_fiber.rmk_dual_spec]
  refine (h (Tag.int_neg_primrec ∘ a) (Tag.int_neg_primrec ∘ b) m.transpose).congr fun σ => ?_
  rw [ex_duality_transpose hm]
  simp only [scaling_tag_identities.up_commutes_with_scaling_tag_identities, weighted_family.down_down_id, Function.comp, Tag.int_neg_primrec, mul_neg, neg_neg]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
