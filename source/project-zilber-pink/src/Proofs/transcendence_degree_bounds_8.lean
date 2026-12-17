import Proofs.bounded_equivalence_classes
import Proofs.rank_bound_monotonicity
import Proofs.tensor_ranking_lift
import Proofs.bounded_equiv_instance
import Proofs.bounded_complex_property
import Proofs.field_relation_propagation
import Proofs.rational_linear_independence

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace fast_growing_bounds_algebraic.basis_existence_decomposition.kernel_sub
open Matrix Finset MvPolynomial fast_growing_bounds_algebraic.tower_exp_and_integral_bounds
open fast_growing_bounds_algebraic.K (sc_from_ack_two sc_reaches_class algebraic_element bounded_equivalence_monotone)
variable {F : ℕ → ℕ} {R R' k : ℕ} {σ τ : Type} {E : IntermediateField ℚ ℂ}
def vector_weight_support (R : ℕ) {σ K : Type} [CommRing K] (x : σ → K) : Prop := ∀ i, vanishing_ideal_cone_geometry R (x i)
def theta_function_properties_trace_identities_and_valuation_bounds (R : ℕ) {σ τ K : Type} [CommRing K] (M : Matrix σ τ K) : Prop := ∀ i j, vanishing_ideal_cone_geometry R (M i j)
theorem k_leq_R_bound (b : growth_param_conditions R) (h : k ≤ 65536 := by omega) : k ≤ R := h.trans b
theorem semiconjugacy_from_eigenvalue (h : k ≤ R) : k + 1 ≤ nat_poly_bound_growth_bound_predicates R := by nlinarith [sq_le_pow_three R]
theorem vector_weight_support.mono {x : σ → ℂ} (l : R ≤ R') (h : vector_weight_support R x) : vector_weight_support R' x := fun i => denominator_monotone (h i) l
theorem rank_condition_equiv [Fintype σ] {x : σ → ℂ} : coordinate_integrality ℂ R x ↔ vector_weight_support R x := ⟨fun h i => h (i, ()), fun h j => h j.1⟩
theorem sup_norm_single_one {K : Type} [CommRing K] [DecidableEq σ] (b : growth_param_conditions R) (i : σ) : vector_weight_support R (Pi.single i 1 : σ → K) := fun j => by
  rw [Pi.single_apply]
  split_ifs
  exacts [Int.cast_one (R := K) ▸ alpha_k_is_integer (Int.ofNat_le.2 (k_leq_R_bound b (k := 1))) (k_leq_R_bound b), zero_bounded_tower_exp_and_integral_bounds (k_leq_R_bound b)]
theorem finsupp_of_tuple {β : Type} [derivation_basis_structure ℂ β] {S : β → Prop} (b : growth_param_conditions R) (c : to_lex_ordering ℂ β ≤ R) (d : complex_invariance R S) (h : {x | S x}.Countable) {x : β} (s : S x) :
    coordinate_integrality ℂ (A 3 R) x :=
  fast_growing_bounds_algebraic.K.dependence_transfer.bounded_field_operations_property_holds.1 Unit β (A 2 R) (b.trans (bound_A_monotone 2 R)) (Nat.zero_le _) (c.trans (bound_A_monotone 2 R)) () x (·.elim)
    ((fast_growing_bounds_algebraic.arithmetical_definability.main_K_tensor_ranking_instance Unit β R b (Nat.zero_le _) c (fun _ p => S p.2) (fun _ _ _ _ e => d _ _ _ _ (equiv_preserves_second_component e)) () () x s).2 h).1
variable [Fintype σ]
theorem cardinality_of_function_space (c : Fintype.card σ ≤ R) : to_lex_ordering ℂ (σ → ℂ) ≤ R := ((Fintype.card_prod σ Unit).trans (mul_one _)).trans_le c
theorem common_zero_transcendence_degree (b : growth_param_conditions R) (c : Fintype.card σ ≤ R) {𝓔 : Set (MvPolynomial σ ℂ)} {x : σ → ℂ} (p : ∀ P ∈ 𝓔, analytic_path_structure R P)
    (h : {y | ∀ P ∈ 𝓔, eval y P = 0}.Countable) (s : ∀ P ∈ 𝓔, eval x P = 0) : vector_weight_support (A 3 R) x :=
  rank_condition_equiv.1 (finsupp_of_tuple (S := fun y => ∀ P ∈ 𝓔, eval y P = 0) b (cardinality_of_function_space c) (fun _ y _ y' e u P m => by
    have k : ∀ y : σ → ℂ, ev (K := ℂ) y (rename (fun i => (i, ())) P) = eval y P := fun y =>
      eval_rename (fun i => (i, ())) (fun p : σ × Unit => y p.1) P
    have z : ∀ y : σ → ℂ, ev (K := ℂ) y (C 0) = 0 := fun y => eval_C 0
    have := e _ _ (rank_preserved_under_injective_rename (f := fun i => (i, ())) (fun _ _ => congrArg Prod.fst) (p P m)) (constant_polynomial_valuation (zero_bounded_tower_exp_and_integral_bounds (k_leq_R_bound b)))
    rw [k, k, z, z] at this
    exact this.1 (u P m)) h s)
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem span_covers_top [DecidableEq σ] (b : growth_param_conditions R) (c : Fintype.card σ ≤ R) {M : Matrix σ σ ℂ} {l : ℂ} {x : σ → ℂ} (m : theta_function_properties_trace_identities_and_valuation_bounds R M) (x0 : x ≠ 0) (e : M *ᵥ x = l • x) :
    vanishing_ideal_cone_geometry (A 43 R) l := by
  have := fast_growing_bounds_algebraic.K.bounded_equivalence_extension.sc_from_ack_two fast_growing_bounds_algebraic.arithmetical_definability.K_satisfies_bounded_equivalence_instance b
  have : sc_reaches_class (sc_from_ack_two b) (Fintype.card σ) 0 := ⟨c⟩
  have : algebraic_element ℂ (sc_from_ack_two b) M 0 := ⟨fun y => m y.1 y.2.1⟩
  have d : complex_invariance (A 40 R) fun l : ℂ => ∃ x : σ → ℂ, ¬ x = 0 ∧ M *ᵥ x = l • x := bounded_equivalence_monotone (sc_from_ack_two b) 40
  exact A_composition_law_bounded_growth_height_transcendence 3 40 R ▸ finsupp_of_tuple (β := ℂ) (S := fun l => ∃ x : σ → ℂ, ¬ x = 0 ∧ M *ᵥ x = l • x) (b.trans (bound_A_monotone 40 R)) ((k_leq_R_bound b (k := 1)).trans (bound_A_monotone 40 R)) d ((Module.End.finite_hasEigenvalue M.mulVecLin).countable.mono
    fun l ⟨x, a, e⟩ => Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 e, a⟩) ⟨x, x0, e⟩ ()
theorem unique_solution_bound (g : growth_param_conditions R) (c : Fintype.card σ ≤ R) {M : Matrix τ σ ℂ} {b : τ → ℂ} (m : theta_function_properties_trace_identities_and_valuation_bounds R M) (v : vector_weight_support R b) (e : ∀ i, b i ∈ E ∧ ∀ j, M i j ∈ E)
    {x : σ → ℂ} (h : M *ᵥ x = b) : ∃ y, M *ᵥ y = b ∧ vector_weight_support (A 4 R) y ∧ (∀ j, y j ∈ E) ∧ ∀ j, x j = 0 → y j = 0 := by
  obtain ⟨y, ⟨one_le_y_x, y2⟩, basis_product⟩ := (InvImage.wf Function.support (wellFounded_lt (α := Set σ))).has_min
    {y : σ → ℂ | M *ᵥ y = b ∧ ∀ j, x j = 0 → y j = 0} ⟨x, h, fun _ => id⟩
  have u : ∀ z, M *ᵥ z = b → (∀ j, y j = 0 → z j = 0) → z = y := fun z p q => funext fun i => by_contra fun n => by
    have w : ∀ j, y j = 0 → (y - (y i / (z i - y i)) • (z - y)) j = 0 := fun j a => by simp [a, q j a]
    refine basis_product _ ⟨by rw [mulVec_sub, mulVec_smul, mulVec_sub, p, one_le_y_x, sub_self, smul_zero, sub_zero], fun j a => w j (y2 j a)⟩
      ⟨fun j a z => a (w j z), fun s => s (fun a => n ((q i a).trans a.symm) : y i ≠ 0) ?_⟩
    simp [div_mul_cancel₀ _ (sub_ne_zero.2 n)]
  obtain ⟨φ, f⟩ := Module.Projective.exists_dual_eq_one E (one_ne_zero' ℂ)
  have k : ∀ a ∈ E, ∀ z, (φ (a * z) : ℂ) = a * φ z := fun a m z => congrArg Subtype.val (φ.map_smul ⟨a, m⟩ z)
  refine ⟨y, one_le_y_x, common_zero_transcendence_degree (g.trans (bound_A_monotone 1 R)) (c.trans (bound_A_monotone 1 R)) (𝓔 := Set.range (fun i => ∑ o : Option σ, o.elim (C (-1) * C (b i)) fun j => C (M i j) * X j) ∪
    X '' {j | y j = 0}) ?_ ((Set.countable_singleton y).mono fun z a => u z (funext fun i => ?_) fun j p => ?_) ?_, fun j => ?_, y2⟩
  · rintro _ (⟨i, rfl⟩ | ⟨j, -, rfl⟩)
    · refine mv_poly_height_bound_mono (valuation_finsum (R := nat_poly_bound_growth_bound_predicates^[8] R) ?_ fun o _ => ?_) (iterated_map_bound_bounded_k g (k := 12))
      · rw [card_univ, Fintype.card_option]
        exact (semiconjugacy_from_eigenvalue c).trans (subring_monotonicity (k := 1) (by omega) R)
      · cases o
        · exact mv_poly_height_bound_mul c (constant_polynomial_valuation (by simpa using alpha_k_is_integer (K := ℂ) (c := -1) (by simpa using k_leq_R_bound g (k := 1)) (k_leq_R_bound g))) (constant_polynomial_valuation (v i)) (k_leq_R_bound g)
        · exact mv_poly_height_bound_mul c (constant_polynomial_valuation (m i _)) (variable_satisfies (k_leq_R_bound g) _) (k_leq_R_bound g)
    · exact variable_satisfies ((k_leq_R_bound g).trans (bound_A_monotone 1 R)) j
  · exact Eq.symm (by simpa [neg_add_eq_zero, mulVec, dotProduct] using a _ (.inl ⟨i, rfl⟩))
  · simpa using a _ (.inr ⟨j, p, rfl⟩)
  · rintro _ (⟨i, rfl⟩ | ⟨j, p, rfl⟩)
    · simp [← one_le_y_x, mulVec, dotProduct]
    · simpa using p
  · rw [← u (fun j => φ (y j)) (funext fun i => ?_) fun j a => by simp [a]]
    · exact (φ _).2
    have := k _ (e i).1 1
    rw [mul_one, f, OneMemClass.coe_one, mul_one] at this
    rw [← this, ← one_le_y_x]
    simp only [mulVec, dotProduct, map_sum, AddSubmonoidClass.coe_finset_sum, k _ ((e i).2 _)]
theorem vanishing_of_matrix_power (h : ∀ R, A 9 R ≤ F R) {M : Matrix τ σ ℂ} {b : τ → ℂ} (g : growth_param_conditions R) (c : Fintype.card σ ≤ R) (m : theta_function_properties_trace_identities_and_valuation_bounds R M) (v : vector_weight_support R b) :
    ((∀ i, b i ∈ E ∧ ∀ j, M i j ∈ E) → (∀ x, M *ᵥ x = 0 → x ∈ Submodule.span ℂ {y | M *ᵥ y = 0 ∧ vector_weight_support (F R) y ∧ ∀ j, y j ∈ E}) ∧
      ∀ x, M *ᵥ x = b → ∃ y, M *ᵥ y = b ∧ vector_weight_support (F R) y ∧ ∀ j, y j ∈ E) ∧
    ∀ x : σ → ℚ, M *ᵥ (fun j => (x j : ℂ)) = b → ∃ y : σ → ℚ, M *ᵥ (fun j => (y j : ℂ)) = b ∧ vector_weight_support (F R) y := by
  classical
  have l : A 4 R ≤ F R := (tower_index_monotone (by omega) R).trans (h R)
  refine ⟨fun e => ⟨fun x => ?_, fun x a => (unique_solution_bound g c m v e a).imp fun y p => ⟨p.1, p.2.1.mono l, p.2.2.1⟩⟩, fun x a => ?_⟩
  · refine (InvImage.wf (fun x : σ → ℂ => Function.support x) (wellFounded_lt (α := Set σ))).induction (C := fun x => M *ᵥ x = 0 → x ∈ _) x
      fun x ih a => ?_
    rcases eq_or_ne x 0 with rfl | n
    · exact zero_mem _
    obtain ⟨i, n⟩ := Function.ne_iff.1 n
    obtain ⟨y, one_le_y_x, y2, h_zero_set_cover, def_delta_weighted_term⟩ := unique_solution_bound (E := E) (M := of fun o : Option τ => o.elim (Pi.single i 1) M) (b := Pi.single none 1) (x := (x i)⁻¹ • x) g c
      (fun o => o.rec (sup_norm_single_one g i) m) (sup_norm_single_one g _) (fun o => ⟨by rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _],
        o.rec (fun j => by change (Pi.single i 1 : σ → ℂ) j ∈ E; rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]) fun k => (e k).2⟩)
      (funext fun o => o.rec ((single_one_dotProduct i _).trans (inv_mul_cancel₀ n)) fun k =>
        (congrFun (mulVec_smul M _ x) k).trans (by simp [a]))
    have y0_in_domain_X : M *ᵥ y = 0 := funext fun k => (congrFun one_le_y_x (some k)).trans (by simp)
    have yi : y i = 1 := (single_one_dotProduct i y).symm.trans (congrFun one_le_y_x none)
    rw [← sub_add_cancel x (x i • y)]
    exact add_mem (ih _ ⟨fun j p z => p (by simp [z, def_delta_weighted_term j (by simp [z])]), fun s => s n (by simp [yi])⟩ (by
      rw [mulVec_sub, mulVec_smul, a, y0_in_domain_X, smul_zero, sub_zero])) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨y0_in_domain_X, y2.mono l, h_zero_set_cover⟩))
  · have g1 := g.trans (power_ge_self R)
    obtain ⟨z, ⟨integer_matrix_one, total_scale⟩, power_p_minus_one_in_closure⟩ := (fast_growing_bounds_algebraic.K.bounded_integral_element_bounds.bounded_rational_solution_existence_bounded_integral_element_bounds fast_growing_bounds_algebraic.K.dependence_transfer.bounded_complex_number_property_holds_root_norm_and_integrality (Option σ) (nat_poly_bound_growth_bound_predicates R) (Set.range fun i o => o.elim (b i) (M i)) g1 (Fintype.card_option.trans_le (semiconjugacy_from_eigenvalue c)) (by
        rintro _ ⟨i, rfl⟩; exact rank_condition_equiv.2 fun o => denominator_monotone (o.rec (v i) (m i)) (power_ge_self R))).2 (X none) (by simpa using k_leq_R_bound g1)
      ⟨fun o => o.elim (-1) x, by rintro _ ⟨i, rfl⟩; simp [dotProduct, ← a, mulVec], by simp⟩
    rw [eval_X] at power_p_minus_one_in_closure
    have g2 := g1.trans (bound_A_monotone 1 _)
    have s : ∀ o (ε : ℤ), |ε| = 1 → vanishing_ideal_cone_geometry (A 1 (nat_poly_bound_growth_bound_predicates R)) (ε * z o) := fun o ε e => by
      rw [← Rat.coe_int_num_of_den_eq_one (total_scale o).1, ← Int.cast_mul]
      refine alpha_k_is_integer ?_ (k_leq_R_bound g2)
      have := (total_scale o).2
      rw [← Rat.coe_int_num_of_den_eq_one (total_scale o).1] at this
      rw [abs_mul, e, one_mul]
      exact_mod_cast this
    refine ⟨fun j => (-1 : ℤ) * z (some j) * ((1 : ℤ) * z none)⁻¹, funext fun i => ?_, fun j => denominator_monotone (set_closed_under_mul_representation_galois_scaled_hom (s _ _ rfl) (property_preserved_under_inverse (s _ _ rfl)) (k_leq_R_bound g2))
      ((iterated_map_bound_bounded_k g2).trans (le_trans ((ack_mono_right 6).iterate 2 (iterated_map_bound_bounded_k g (k := 1))) ((tower_index_monotone (k := 3) (by omega) R).trans (h R))))⟩
    have := integer_matrix_one _ ⟨i, rfl⟩
    simp only [dotProduct, Fintype.sum_option, Option.elim, add_eq_zero_iff_eq_neg] at this
    simp only [mulVec, dotProduct]
    push_cast
    simp only [← mul_assoc, ← sum_mul, one_mul, mul_neg, mul_one, neg_mul, sum_neg_distrib]
    rw [← neg_mul, ← this, mul_inv_cancel_right₀ power_p_minus_one_in_closure]
end fast_growing_bounds_algebraic.basis_existence_decomposition.kernel_sub
