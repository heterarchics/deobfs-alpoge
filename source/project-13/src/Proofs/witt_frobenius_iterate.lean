import Proofs.witt_vector_frobenius_8
import Mathlib.RingTheory.WittVector.TeichmullerSeries

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

namespace frobenius_iterate_coefficient_2

variable {p : ℕ} [Fact p.Prime]

theorem frobenius_symm_iterate (j : ℕ) (s : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :
    (frobeniusEquiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p).symm^[j] (s ^ p ^ j) = s := by
  induction j generalizing s with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ', pow_mul, ih, ← frobenius_def,
        frobeniusEquiv_symm_apply_frobenius]

theorem iterated_frobenius_coeff (k j : ℕ) (x : witt_vector_over_Zp p) :
    ((WittVector.frobenius : witt_vector_over_Zp p →+* witt_vector_over_Zp p)^[k] x).coeff j = x.coeff j ^ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul,
                   ← pow_succ]

theorem frobenius_coefficient_bound_frobenius_iterate_coefficient {m D j : ℕ} (hj : j ≤ m) {x z : witt_vector_over_Zp p}
    (hx : (WittVector.frobenius : witt_vector_over_Zp p →+* witt_vector_over_Zp p)^[D + m] x = z) :
    inverse_iterate_frobenius D ((frobeniusEquiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p).symm^[j] (z.coeff j)) = x.coeff j ^ p ^ (m - j) := by
  rw [inverse_iterate_frobenius, RingEquiv.symm_apply_eq, iterateFrobeniusEquiv_apply, iterateFrobenius_def, ← hx,
    iterated_frobenius_coeff, ← pow_mul, ← pow_add,
    show D + m = m - j + D + j by omega, pow_add, pow_mul, frobenius_symm_iterate]

theorem zmod_val_to_witt_vector_eq_pow {n j : ℕ} (hj : j < n) : (((p : ZMod (p ^ n)) ^ j).val : witt_vector_over_Zp p) =
    (p : witt_vector_over_Zp p) ^ j := by
  rw [← Nat.cast_pow, ZMod.val_natCast, Nat.mod_eq_of_lt
      (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hj),
    Nat.cast_pow]

theorem of_witt_vector_fundamentals_2 [NeZero p] (y : witt_vector_over_Zp p) : matrix_submodule_retraction (embedding_matrix y) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have h0 := congrFun h false
  simp [embedding_matrix] at h0

variable [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ξ : morphism_family_type W n}
  {V : Bool → product_finite_type → ZMod (p ^ n)}
  {L : ZMod (p ^ n) → filtration_pair W.M}

theorem teichmuller_approximation_bound (hU : teichmuller_additive_shift_invariance ξ V L) (a : Unit × Fin n → ℝ≥0)
    (l : List (ZMod (p ^ n) × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (y : witt_vector_over_Zp p) :
    ∃ c : ℝ, ∀ᶠ D in atTop, witt_congruence_pair (units_to_order_iso (l.map fun q => conjugated_toral_element L D q.1 (inverse_iterate_frobenius D q.2)).prod • ξ V
        (embedding_matrix y) a)
      (ξ V (embedding_matrix (y + (l.map fun q => WittVector.teichmuller p q.2 * (q.1.val : witt_vector_over_Zp p)).sum)) a)
          (c / (p : ℝ) ^ D) := by
  induction l generalizing y with
  | nil => exact ⟨0, .of_forall fun D => by simpa using witt_congruence_pair.Le_refl _ le_rfl⟩
  | cons q l ih =>
    obtain ⟨c₁, h₁⟩ := ih y
    obtain ⟨c₂, h₂⟩ := hU q.1 q.2 (y + (l.map fun q =>
        WittVector.teichmuller p q.2 * (q.1.val : witt_vector_over_Zp p)).sum) a
    refine ⟨c₁ + c₂, ?_⟩
    filter_upwards [h₁, h₂] with D obtain_extra d_bound
    rw [List.map_cons, List.prod_cons, map_mul, mul_smul, List.map_cons, List.sum_cons, add_div,
      show ∀ u v : witt_vector_over_Zp p, y + (u + v) = y + v + u from fun u v => by ring]
    exact (obtain_extra.smul _).trans d_bound

end frobenius_iterate_coefficient_2

open frobenius_iterate_coefficient_2 in
theorem main_result_12 : frobenius_iterate_coefficient_2 := by
  intro p _ _ W m ζ ξ V L hT hV hU z y a
  set t : ℕ → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p := fun j => (frobeniusEquiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p).symm^[j] (z.coeff j) with ht
  obtain ⟨c, hc⟩ := teichmuller_approximation_bound hU a (List.ofFn fun j : Fin (m + 1) =>
      ((p : ZMod (p ^ (m + 1))) ^ (j : ℕ), t j)) y
  have sum_eq : ((List.ofFn fun j : Fin (m + 1) => ((p : ZMod (p ^ (m + 1))) ^ (j : ℕ), t j)).map
      fun q => WittVector.teichmuller p q.2 * (q.1.val : witt_vector_over_Zp p)).sum =
      ∑ i ≤ m, WittVector.teichmuller p (t i) * (p : witt_vector_over_Zp p) ^ i := by
    rw [List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_def]
    rw [Finset.sum_congr rfl fun (j : Fin (m + 1)) _ => by rw [zmod_val_to_witt_vector_eq_pow j.2],
      Fin.sum_univ_eq_sum_range (fun i => WittVector.teichmuller p (t i) * (p : witt_vector_over_Zp p) ^ i)]
    exact Finset.sum_congr (by ext i; simp) fun _ _ => rfl
  have basis_vector_as_linear_combination : ξ V (embedding_matrix (y + z)) a =
      ξ V (embedding_matrix (y + ∑ i ≤ m, WittVector.teichmuller p (t i) * (p : witt_vector_over_Zp p) ^ i)) a := by
    refine hT.congr V _ _ a hV (of_witt_vector_fundamentals_2 _) fun _ b => ?_
    cases b
    · simp [embedding_matrix]
    · simpa [embedding_matrix, ht] using WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff z m
  refine ⟨c, hc.mono fun D hD x hx => ?_⟩
  rw [basis_vector_as_linear_combination, ← sum_eq]
  convert hD using 3
  rw [witt_vector_unit, List.map_ofFn]
  congr 2
  funext j
  simp only [Function.comp_apply, ht, frobenius_coefficient_bound_frobenius_iterate_coefficient (Nat.lt_succ_iff.1 j.2) hx,
      Nat.add_sub_cancel]

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

variable {p o : ℕ}

private theorem private_embedding_property [Fact p.Prime] (ι : ℕ ↪ ℕ) :
    uniform_random_variable (fun ω b => bool_indexed_family_zmod (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p o)) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p o)) 0 b ω) := by
  have h := (coordinate_eval_is_measurable (ι := ι) (1 : transfer_structure_congruence p o) 2).comp
    (probabilistic_independence_bounds.equiv_preserves_independence_probabilistic_independence_bounds (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (o + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [bool_indexed_family_zmod, probabilistic_independence_bounds.step_update, Equiv.arrowCongr, finTwoEquiv]

private theorem update_eq_pair_eval (ι : ℕ ↪ ℕ) (z : ZMod (p ^ (o + 1))) :
    Function.update (fun k : Bool => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds k.toNat : finsupp_zmod_p_pow p o)) false
      (teichmuller_rep_eval ι (∑ k : Bool, (if k then z else 1) • single_finsupp_probabilistic_independence_bounds k.toNat : finsupp_zmod_p_pow p o)) =
      bool_indexed_family_zmod (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p o)) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p o)) z := by
  funext b ω
  simp only [Fintype.sum_bool, teichmuller_rep_eval, probabilistic_independence_bounds.eval_poly_add_gl2_transform_polynomials, probabilistic_independence_bounds.eval_smul_probabilistic_independence_bounds_2]
  cases b <;> simp [bool_indexed_family_zmod, add_comm]

private theorem scale_index_identity (z : ZMod (p ^ (o + 1))) :
    span_scaled_element (single_finsupp_probabilistic_independence_bounds 0 + z • single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p o) (o + 1) =
                         to_subspace_family (∑ k : Bool, (if k then z else 1) • single_finsupp_probabilistic_independence_bounds k.toNat : finsupp_zmod_p_pow p o) := by
  simp [span_scaled_element, to_subspace_family, add_comm]

theorem witt_transfer_property_holds : level_compatibility_property := by
  intro p _ _ W _ D S U lam o hU hI ok ξ ι Ω X φ hφ hξ val
  refine ⟨private_embedding_property ι, fun z => ?_⟩
  let i : Bool ↪ ℕ := ⟨Bool.toNat, fun a b h => by cases a <;> cases b <;> simp_all⟩
  obtain ⟨N, hN, up, eval_composed_with_w_nonzero⟩ := hξ.1.2 ι i false (fun k => if k then z else 1) rfl
  have hNX : N = (X.half_module z).map hφ := by
    refine filtration_pair.ext ?_ ?_
    · rw [up]
      change _ = map_field_element hφ (X.half_module z).up
      rw [equivariant_zeta_structure.element_up_equals_zeta, map_field_element, val _ (.inl (component_is_fg _ _)), scale_index_identity]
      rfl
    · rw [eval_composed_with_w_nonzero]
      change _ = map_field_element hφ (X.half_module z).eval_composed_with_w_nonzero
      rw [equivariant_zeta_structure.element_equals_zeta_hyp, map_field_element, val _ (.inr (hyp_preserves_fg _ _))]
      rfl
  rw [← hNX, ← update_eq_pair_eval ι z]
  exact hN

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

private theorem automorphic_data_construction_for_embedding {p o : ℕ} [Fact p.Prime] (ι : ℕ ↪ ℕ) :
    uniform_random_variable (fun ω b => bool_indexed_family_zmod (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p o)) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p o)) 0 b ω) := by
  have h := probabilistic_independence_bounds.uniform_random_variable.comp (coordinate_eval_is_measurable (ι := ι) (1 : transfer_structure_congruence p o) 2)
    (probabilistic_independence_bounds.equiv_preserves_independence_probabilistic_independence_bounds (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (o + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [bool_indexed_family_zmod, Equiv.arrowCongr, probabilistic_independence_bounds.step_update] <;> rfl

theorem base_case_property_witt_vector_fundamentals_3 : base_case_property_witt_vector_fundamentals_2 := by
  intro p _ _ W _ D S U lam o hU hI ok ξ ι Ω X φ hφ hξ hX
  have bound_monotone_exponent : ((X.half_module 0).map hφ).up = S.G (indicator_nnreal_module_map_teichmuller U) (o + 1) (o + 1) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p o)) := by
    show map_field_element hφ (X.half_module 0).up = _
    rw [X.element_up_equals_zeta, zero_smul, add_zero]
    refine (hX _ (.inl (component_is_fg _ _))).trans ?_
    rw [S.fg_s_implies_s_eq (component_is_fg _ _), S.lift_of_component ok.pf holds_for_l le_rfl]
  rw [bound_monotone_exponent]
  have hE : uniform_random_variable fun ω (_ : Unit) => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p o) ω :=
    probabilistic_independence_bounds.uniform_random_variable.comp (single_eval_is_measurable holds_for_l) (probabilistic_independence_bounds.equiv_preserves_independence_probabilistic_independence_bounds (Equiv.funUnique Unit _).symm)
  have h_homogeneous : (fun (α : Unit) ω => ∑ β, (((Matrix.of fun (_ : Unit) (b : Bool) =>
      if b then (0 : ℤ) else 1) α β :
      ℤ) : ZMod (p ^ (o + 1))) * bool_indexed_family_zmod (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p o)) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p o)) 0 β ω) =
      fun _ => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p o) := by
    funext α ω
    simp [bool_indexed_family_zmod]
  have hframe : matrix_submodule_retraction (1 : Matrix Unit Unit (witt_vector_over_Zp p)) := by
    refine linearIndependent_unique_iff.2 fun h => ?_
    simpa using congrFun h ()
  have pullback_pos_def_instance := hξ.2.pull (A := Unit) (σ := Unit)
    (bool_indexed_family_zmod (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p o)) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p o)) 0)
    (Matrix.of fun _ b => if b then 0 else 1) 1 (Pi.single ((), Fin.last o) 1)
        (automorphic_data_construction_for_embedding ι)
    (by rw [funext fun ω => funext fun α => congrFun (congrFun h_homogeneous α) ω]; exact hE) hframe
  have height_bound_bilinear : (1 : Matrix Unit Unit (witt_vector_over_Zp p)) *
      (Matrix.of fun (_ : Unit) (b : Bool) => if b then (0 : ℤ) else 1).map
      (Int.cast : ℤ → witt_vector_over_Zp p) = embedding_matrix 0 := by
    ext _ b
    cases b <;> simp [embedding_matrix]
  have hbase : ξ (fun _ : Unit => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p o)) (1 : Matrix Unit Unit (witt_vector_over_Zp p))
      (Pi.single ((), Fin.last o) 1) =
      S.G (indicator_nnreal_module_map_teichmuller U) (o + 1) (o + 1) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p o)) := by
    refine (hξ.2.base _ _ hE).trans ?_
    rw [S.fst_divisor_height_single ok.pf hE, Fin.val_last]
  refine hbase.symm.trans ((congrArg (fun Z : Unit → product_finite_type → ZMod (p ^ (o + 1)) =>
    ξ Z (1 : Matrix Unit Unit (witt_vector_over_Zp p)) (Pi.single ((), Fin.last o) 1)) h_homogeneous.symm).trans
        (pullback_pos_def_instance.trans ?_))
  exact congrArg (fun w : Matrix Unit Bool (witt_vector_over_Zp p) =>
    ξ (bool_indexed_family_zmod (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p o)) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p o)) 0) w
        (Pi.single ((), Fin.last o) 1)) height_bound_bilinear

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

section Blocks
open entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {Dg : dense_data_structure W} [W.IsDense] (S : zeta_function_structure Dg) {U : Set ℝ}
  {lam : ℝ≥0}
  (ok : valid_encoding_structure_conditional_midpoint_protocol p (indicator_nnreal_module_map_teichmuller U) lam)
include ok

private theorem group_action_on_coefficient {m : ℕ} (ι : ℕ ↪ ℕ) (g : probabilistic_independence_bounds.equiv_relabeling_as_monodromy_matrix) {a : finsupp_zmod_p_pow p m}
    (ha : is_initial_value a) {i : ℕ}
    (hi : i ≤ m + 1) : g • S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι (span_scaled_element a i) =
        S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) i (loc_rename g (teichmuller_rep_eval ι a)) := by
  rw [S.fg_s_implies_s_eq (component_is_fg a i), S.lift_of_component ok.pf ha hi, (S.S_G_is ok.pf hi).eqv g _ (single_eval_is_measurable ha)]

private theorem sweep_map_orthogonality {m m' : ℕ} {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') {N : cost_structure p m}
    {N' : cost_structure p m'}
    (hN : fg_or_eventually N) (hN' : fg_or_eventually N') : inner_product_form (S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι N) (S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι' N') = 0 :=
  let ⟨_, _, on⟩ := S.fg_satisfaction_and_bound ok hN
  let ⟨_, _, h_valid_index⟩ := S.fg_satisfaction_and_bound ok hN'
  probabilistic_independence_bounds.inner_prod_disjoint_supports (disjoint_supports_for_distinct_embeddings h _ _ _ _) (S.fg_satisfaction_and_bound ok hN).1 on h_valid_index

variable [NeZero p]

private theorem G_equals_single {m n : ℕ} (hm : m < n) {L : product_finite_type → ZMod (p ^ n)}
    (hL : uniform_random_variable fun ω (_ : Unit) => L ω)
    {i : Fin n} (hi : (i : ℕ) ≤ m) : S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) (i + 1) (probabilistic_independence_bounds.subgroup_map p (m + 1) ∘ L) =
      S.weighted_sum_of_generators (indicator_nnreal_module_map_teichmuller U) n (fun _ : Unit => L) (Pi.single ((), i) 1) := by
  rw [S.fst_divisor_height_single ok.pf hL, ← S.S_G_up_compatibility (Nat.succ_le_succ hi) hm]

private def construct_witt_vector_fundamentals {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ}
    {E : σ × Bool → product_finite_type → ZMod (p ^ n)}
    (hj : ∀ β, j β < n) (hE : uniform_random_variable fun ω α => E α ω) (ι : σ → ℕ ↪ ℕ) (g : probabilistic_independence_bounds.equiv_relabeling_as_monodromy_matrix)
    (sep : ∀ β β' l l', ι β l = ι β' l' → β = β')
    (hg : ∀ β b, loc_rename g (probabilistic_independence_bounds.single_entry_row (p ^ (j β + 1)) (ι β (Bool.toNat b))) =
        probabilistic_independence_bounds.subgroup_map p (j β + 1) ∘ E (β, b))
    (Ω : σ → finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (X : ∀ β, equivariant_zeta_structure (j β) (Ω β) (inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U)))
    (φ : ∀ β, (Ω β).tomatroid_structure_entropy_decomposition_determinant_2.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_2) (hφ : ∀ β, finite_strict_complete_distance.preserves_length (φ β))
    (e : ∀ β N, fg_or_eventually N → finite_strict_complete_distance.cone_maps_to_cone (φ β) (hφ β Unit) ((X β).ζ N) = S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam (ι β) N) :
    multi_block_zeta_structure (S.weighted_sum_of_generators (indicator_nnreal_module_map_teichmuller U) n) (inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U)) j E :=
  have val : ∀ β N, fg_or_eventually N → finite_strict_complete_distance.cone_maps_to_cone ((W.act.hom g).comp (φ β)) (((hφ β).comp (W.log_bound_invariant g)) Unit)
      ((X β).ζ N) =
      g • S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam (ι β) N := fun β N hN => by
    rw [← e β N hN]
    rfl
  { Ω := Ω, X := X, φ := fun β => (W.act.hom g).comp (φ β), log_cubed_bound := fun β => (hφ β).comp (W.log_bound_invariant g)
    greedy_orthogonal_outside := fun β β' N N' ne hN hN' => by
      rw [val β N hN, val β' N' hN', smul_invariant_pairing]
      exact sweep_map_orthogonality S ok (fun l l' e => ne (sep _ _ _ _ e)) hN hN'
    h_index_le_j := fun β y i hi => by
      rw [val β _ (.inl (component_is_fg _ _)), group_action_on_coefficient S ok _ g (linear_element_satisfies_property _) (Nat.succ_le_succ hi),
        ← G_equals_single S ok (hj β) (linear_combination_preserves_independence_module_map_teichmuller hE β y) hi]
      congr 1
      funext ω
      have Z := congrFun (hg β false) ω
      have X := congrFun (hg β true) ω
      simp only [Function.comp_apply, Bool.toNat_false, Bool.toNat_true] at Z X
      simp only [teichmuller_rep_eval, eval_poly_add_gl2_transform_polynomials, eval_smul_probabilistic_independence_bounds_2, eval_single_basis, Function.comp_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul,
        probabilistic_independence_bounds.cast_zmod_add (hj β), probabilistic_independence_bounds.cast_zmod_mul (hj β), Z, X]
    pair_element_is_X := fun β i hi => by
      rw [val β _ (.inl (component_is_fg _ _)), group_action_on_coefficient S ok _ g one_satisfies_property_module_map_teichmuller (Nat.succ_le_succ hi),
        ← G_equals_single S ok (hj β) (projection_preserves_independence_module_map_teichmuller hE β) hi, teichmuller_rep_eval, eval_single_basis, ← hg β true, Bool.toNat_true] }

end Blocks

section Action
variable {p : ℕ} [Fact p.Prime]

private theorem of_witt_vector_fundamentals_2 (z : witt_vector_over_Zp p) : matrix_submodule_retraction (embedding_matrix z) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h false
  simp [embedding_matrix] at this

private theorem teichmuller_diag_property {σ : Type} [Fintype σ] [DecidableEq σ] (β : σ) (z : witt_vector_over_Zp p) :
    matrix_submodule_retraction (single_entry_matrix_algebraic_number_theory_minkowski β z) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h (β, false)
  simp [single_entry_matrix_algebraic_number_theory_minkowski] at this

private def matrix_selector {σ : Type} [DecidableEq σ] (β : σ) : Matrix Bool (σ × Bool) ℤ :=
  fun b α => if α = (β, b) then 1 else 0

private theorem indicator_matrix_multiplication_identity {σ : Type} [Fintype σ] [DecidableEq σ] (β : σ) (z : witt_vector_over_Zp p) :
    embedding_matrix z * (matrix_selector β).map (Int.cast : ℤ → witt_vector_over_Zp p) = single_entry_matrix_algebraic_number_theory_minkowski β z := by
  refine Matrix.ext fun u ⟨γ, b⟩ => ?_
  by_cases h : γ = β <;> cases b <;> simp [Matrix.mul_apply, embedding_matrix, single_entry_matrix_algebraic_number_theory_minkowski, matrix_selector, h]

private theorem sum_over_exceptional_set {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} (β : σ)
    (Z : σ × Bool → product_finite_type → ZMod q)
    (b : Bool) (ω : product_finite_type) : ∑ α, ((matrix_selector β b α : ℤ) : ZMod q) * Z α ω = Z (β, b) ω := by
  simp [matrix_selector]

end Action

theorem level_induction_main_result : level_induction_property := by
  intro p _ _ W _ Dg S U lam m hU hI ok full agree uniform_height_bound_for_genus_at_least_two ξ hξ σ _ _ j hj E hE
  obtain ⟨ι, g, sep, hg⟩ := pairwise_disjoint_renamings hj hE
  choose Ω X φ hφ e using fun β => S.sweep_map_factorization hU hI ok (j β) (ι β)
  refine ⟨construct_witt_vector_fundamentals S ok hj hE ι g sep hg Ω X φ hφ e, fun β z => ?_⟩
  obtain ⟨index_map_x, neg_varpi_le_xi⟩ := full (j β)
  obtain ⟨c, hc⟩ := uniform_height_bound_for_genus_at_least_two (j β) index_map_x (ι β) (Ω β) (X β) (φ β) (hφ β) neg_varpi_le_xi (e β) z
  have morphism_evaluation_at_points : uniform_random_variable fun ω α => probabilistic_independence_bounds.subgroup_map p (j β + 1) (E α ω) := teichmuller_lift_preserves_independence hE fun _ => hj β
  have h_lift_preserves_pair : uniform_random_variable fun ω b => probabilistic_independence_bounds.subgroup_map p (j β + 1) (E (β, b) ω) :=
    morphism_evaluation_at_points.comp (probabilistic_independence_bounds.surj_hom_preserves_independence (AddMonoidHom.pi fun b : Bool =>
      Pi.evalAddMonoidHom (fun _ : σ × Bool => ZMod (p ^ (j β + 1))) (β, b)) fun c =>
        ⟨fun α => if α.1 = β then c α.2 else 0, funext fun b => by simp⟩)
  have h_point_eq : ∀ b ω, bool_indexed_family_zmod (teichmuller_rep_eval (ι β) (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p (j β))) (teichmuller_rep_eval (ι β) (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p (j β))) 0 b
      (g.1.symm ω) =
      probabilistic_independence_bounds.subgroup_map p (j β + 1) (E (β, b) ω) := fun b ω => by
    have := congrFun (hg β b) ω
    cases b <;> simpa [bool_indexed_family_zmod, teichmuller_rep_eval, probabilistic_independence_bounds.eval_single_basis] using this
  have hV0 : uniform_random_variable fun ω b => bool_indexed_family_zmod (teichmuller_rep_eval (ι β) (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p (j β)))
      (teichmuller_rep_eval (ι β) (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p (j β))) 0 b ω := by
    convert h_lift_preserves_pair.loc_rename g⁻¹ using 1
    funext ω b
    simp [← h_point_eq, Equiv.Perm.inv_def]
  have rhs : ξ E (single_entry_matrix_algebraic_number_theory_minkowski β z) (Pi.single ((), ⟨j β, hj β⟩) 1) =
      g • index_map_x (bool_indexed_family_zmod (teichmuller_rep_eval (ι β) (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p (j β))) (teichmuller_rep_eval (ι β) (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p (j β))) 0) (embedding_matrix z)
        (Pi.single ((), Fin.last (j β)) 1) := by
    calc ξ E (single_entry_matrix_algebraic_number_theory_minkowski β z) (Pi.single ((), ⟨j β, hj β⟩) 1)
        = index_map_x (fun α ω => probabilistic_independence_bounds.subgroup_map p (j β + 1) (E α ω)) (single_entry_matrix_algebraic_number_theory_minkowski β z)
            (Pi.single ((), Fin.last (j β)) 1) :=
          (agree (j β) (hj β) ξ index_map_x hξ neg_varpi_le_xi E (single_entry_matrix_algebraic_number_theory_minkowski β z) hE (teichmuller_diag_property β z) trivial).symm
      _ = index_map_x (fun α ω => probabilistic_independence_bounds.subgroup_map p (j β + 1) (E α ω))
          (embedding_matrix z * (matrix_selector β).map (Int.cast : ℤ → witt_vector_over_Zp p))
          (Pi.single ((), Fin.last (j β)) 1) := by rw [indicator_matrix_multiplication_identity]
      _ = index_map_x (fun b ω => ∑ α, ((matrix_selector β b α : ℤ) : ZMod (p ^ (j β + 1))) * probabilistic_independence_bounds.subgroup_map p (j β + 1)
          (E α ω))
          (embedding_matrix z) (Pi.single ((), Fin.last (j β)) 1) :=
          (neg_varpi_le_xi.2.pull _ _ _ _ morphism_evaluation_at_points
              (by convert h_lift_preserves_pair using 1; funext ω b; exact sum_over_exceptional_set β
                    (fun α ω => probabilistic_independence_bounds.subgroup_map p (j β + 1) (E α ω)) b ω) (of_witt_vector_fundamentals_2 z)).symm
      _ = index_map_x (fun b => loc_rename g (bool_indexed_family_zmod (teichmuller_rep_eval (ι β) (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p (j β)))
          (teichmuller_rep_eval (ι β) (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p (j β))) 0 b))
          (embedding_matrix z) (Pi.single ((), Fin.last (j β)) 1) := by
          congr 1
          funext b ω
          exact (sum_over_exceptional_set β (fun α ω => probabilistic_independence_bounds.subgroup_map p (j β + 1) (E α ω)) b ω).trans
              (h_point_eq b ω).symm
      _ = _ := (neg_varpi_le_xi.2.r_equivariance_under_sl2z _ _ _ g hV0 (of_witt_vector_fundamentals_2 z)).symm
  refine ⟨c, hc.mono fun D hD x hx => ?_⟩
  have of_target := (preserved_under_map_module_map_teichmuller_2 (W.log_bound_invariant g)).2 (hD x hx)
  rw [map_field_element_smul_units (W.log_bound_invariant g), witt_poly_commutes_hom _ _ (W.log_bound_invariant g)] at of_target
  beta_reduce
  rw [rhs]
  exact of_target

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle

end

end
