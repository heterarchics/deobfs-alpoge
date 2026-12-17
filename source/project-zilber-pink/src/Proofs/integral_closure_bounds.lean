import Proofs.lie_algebra_weight_support
import Proofs.matrix_det_nullspace
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.p_adic_quotient_completion
open Matrix Filter MvPowerSeries
open W (bounded_integral_element_conjecture_hypothesis_coercions)
open W.matrix_determinant_and_nullspace (mono integrable_zero_2 one_2 mul prop_to_sign height_prod_le linear_combination_of_evaluations null_space_span_bound_bounded_integral_element one_point_case_split_teichmuller_lift_aggregation)

variable {B B' : ℝ} {x y : ℂ}

theorem integral_add_bounded_approximation_and_integrality (h : bounded_integral_element_conjecture_hypothesis_coercions B x) (h' : bounded_integral_element_conjecture_hypothesis_coercions B y) : bounded_integral_element_conjecture_hypothesis_coercions (B + 1) (x + y) := ⟨h.1.add h'.1, fun σ => by
  rw [map_add, Real.exp_add]
  nlinarith [norm_add_le (σ x) (σ y), h.2 σ, h'.2 σ, Real.add_one_le_exp 1, Real.exp_pos B]⟩
theorem integral_monotone_bound (h : bounded_rational_scaling B x) (e : B ≤ B') : bounded_rational_scaling B' x := let ⟨d, a, b, c⟩ := h; ⟨d, a, mono b e, mono c e⟩
theorem integral_of_nonneg_bound (h : bounded_integral_element_conjecture_hypothesis_coercions B x) (e : 0 ≤ B) : bounded_rational_scaling B x := ⟨1, one_ne_zero, mono one_2 e, by rwa [one_mul]⟩
theorem coercion_mul_is_mul (h : bounded_rational_scaling B x) (h' : bounded_rational_scaling B' y) : bounded_rational_scaling (B + B') (x * y) :=
  let ⟨d, a, b, c⟩ := h
  let ⟨d', a', b', c'⟩ := h'
  ⟨d * d', mul_ne_zero a a', mul b b', mul_mul_mul_comm d x d' y ▸ mul c c'⟩
theorem integral_add_strict (h : bounded_rational_scaling B x) (h' : bounded_rational_scaling B' y) : bounded_rational_scaling (B + B' + 1) (x + y) :=
  let ⟨d, a, b, c⟩ := h
  let ⟨d', a', b', c'⟩ := h'
  ⟨d * d', mul_ne_zero a a', mono (mul b b') (by linarith), by convert integral_add_bounded_approximation_and_integrality (mul c b') (mul b c') using 1; ring⟩
theorem anti_commute_lift (h : bounded_rational_scaling B x) : bounded_rational_scaling B (-x) := let ⟨d, a, b, c⟩ := h; ⟨d, a, b, by simpa using prop_to_sign c 1⟩
theorem ultraproduct_inv (h : bounded_rational_scaling B x) : bounded_rational_scaling B x⁻¹ := by
  rcases eq_or_ne x 0 with rfl | x0
  · rwa [_root_.inv_zero]
  · obtain ⟨d, a, b, c⟩ := h
    exact ⟨d * x, mul_ne_zero a x0, c, by rwa [mul_inv_cancel_right₀ x0]⟩
theorem den {κ : Type} [Fintype κ] (a : κ → ℂ) (h : ∀ j, bounded_rational_scaling B (a j)) : ∃ d, d ≠ 0 ∧ ∀ j, bounded_integral_element_conjecture_hypothesis_coercions (Fintype.card κ * B) (d * a j) := by
  classical
  choose d d0 h1 h2 using h
  refine ⟨∏ j, d j, Finset.prod_ne_zero_iff.2 fun j _ => d0 j, fun j => ?_⟩
  have := height_prod_le Finset.univ (fun l => d l * if l = j then a j else 1) (fun _ => B) fun l _ => by
    split_ifs with e
    · exact e ▸ h2 l
    · rw [mul_one]; exact h1 l
  rwa [Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos (Finset.mem_univ j), Finset.sum_const, nsmul_eq_mul] at this

theorem root_of_integral_poly_is_integral {Q : Polynomial ℂ} (Q_nonneg_diagonal : Q ≠ 0) (h : ∀ i, bounded_integral_element_conjecture_hypothesis_coercions B (Q.coeff i)) (r : Q.IsRoot x) : bounded_rational_scaling (B + 1) x := by
  refine ⟨Q.leadingCoeff, Polynomial.leadingCoeff_ne_zero.2 Q_nonneg_diagonal, mono (h _) (by linarith), ?_, fun σ => ?_⟩
  · obtain ⟨P, rfl⟩ := (Polynomial.mem_lifts (f := algebraMap (integralClosure ℤ ℂ) ℂ) Q).1
      ((Polynomial.lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, (h i).1⟩, rfl⟩)
    rw [Polynomial.leadingCoeff_map_of_injective Subtype.val_injective]
    exact isIntegral_trans _ (isIntegral_leadingCoeff_smul P x (by rwa [Polynomial.aeval_def, ← Polynomial.eval_map]))
  · have a := (r.map (f := σ.toRingHom)).norm_lt_cauchyBound (Polynomial.map_ne_zero Q_nonneg_diagonal)
    have b : (Finset.range (Q.map σ.toRingHom).natDegree).sup (‖(Q.map σ.toRingHom).coeff ·‖₊) ≤ ⟨_, (Real.exp_pos B).le⟩ :=
      Finset.sup_le fun i _ => by rw [Polynomial.coeff_map]; exact (h i).2 σ
    rw [Polynomial.cauchyBound, Polynomial.leadingCoeff_map] at a
    have c : ‖σ x‖ ≤ Real.exp B / ‖σ Q.leadingCoeff‖ + 1 :=
      NNReal.coe_le_coe.2 (a.le.trans (add_le_add (div_le_div_of_nonneg_right b zero_le) le_rfl))
    have d : 0 < ‖σ Q.leadingCoeff‖ := norm_pos_iff.2 ((_root_.map_ne_zero σ).2 (Polynomial.leadingCoeff_ne_zero.2 Q_nonneg_diagonal))
    have e : ‖σ Q.leadingCoeff‖ ≤ _ := (h _).2 σ
    replace c := mul_le_mul_of_nonneg_left c d.le
    rw [mul_add, mul_div_cancel₀ _ d.ne'] at c
    rw [map_mul, norm_mul, Real.exp_add]
    nlinarith [Real.add_one_le_exp 1, Real.exp_pos B]
theorem factorization_exponent_stability_result {P : Polynomial ℂ} {n : ℕ} (P0 : P ≠ 0) (hn : P.natDegree < n) (h : ∀ i : Fin n, bounded_rational_scaling B (P.coeff i)) (r : P.IsRoot x) :
    bounded_rational_scaling (n * B + 1) x := by
  obtain ⟨d, d0, hd⟩ := den _ h
  rw [Fintype.card_fin] at hd
  refine root_of_integral_poly_is_integral (Q := .C d * P) (mul_ne_zero (Polynomial.C_ne_zero.2 d0) P0) (fun i => ?_) (r.dvd (dvd_mul_left _ _))
  rw [Polynomial.coeff_C_mul]
  by_cases e : i < n
  · exact hd ⟨i, e⟩
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]; exact integrable_zero_2

theorem proj (ρ α β : Type) [Fintype ρ] [Fintype α] [Fintype β] : ∃ K : ℕ, ∀ (B : ℝ) (M : Matrix ρ α ℂ) (M' : Matrix ρ β ℂ),
    1 ≤ B → (∀ i j, bounded_rational_scaling B (M i j)) → (∀ i j, bounded_rational_scaling B (M' i j)) → ∃ L : Matrix α α ℂ, (∀ i j, bounded_integral_element_conjecture_hypothesis_coercions (K * B) (L i j)) ∧
      ∀ a, (∃ c, M *ᵥ a = M' *ᵥ c) ↔ L *ᵥ a = 0 := by
  classical
  set r := Fintype.card ρ with hr
  refine ⟨r + (r * (Fintype.card (ρ × β) + r) + Fintype.card (ρ × α)), fun B M M' germ_valuation_axioms h h' => ?_⟩
  obtain ⟨d, d0, hd⟩ := den (fun z : ρ × α => M z.1 z.2) fun z => h _ _
  obtain ⟨d', h_finrank_nonneg_2, hd'⟩ := den (fun z : ρ × β => M' z.1 z.2) fun z => h' _ _
  have H := null_space_span_bound_bounded_integral_element β ρ (fun j i => d' * M' i j) _ r (by positivity) (fun j i => hd' (i, j))
    ((Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card ℂ).le)
  have e0 : ∀ v : ρ → ℂ, (∀ j, (fun i => d' * M' i j) ⬝ᵥ v = 0) ↔ v ᵥ* M' = 0 := fun v =>
    (forall_congr' fun j => by simp [dotProduct, vecMul, mul_assoc, ← Finset.mul_sum, h_finrank_nonneg_2, mul_comm (v _)]).trans funext_iff.symm
  simp only [e0] at H
  set S := {v : ρ → ℂ | v ᵥ* M' = 0 ∧ ∀ j, bounded_integral_element_conjecture_hypothesis_coercions (r * (Fintype.card (ρ × β) * B + r)) (v j)}
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ ((fun v => v ᵥ* (d • M)) '' S)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin _).trans_le
    ((Submodule.finrank_le (Submodule.span ℂ ((fun v => v ᵥ* (d • M)) '' S))).trans (Module.finrank_fintype_fun_eq_card ℂ).le))
  have sp : ∀ {κ : Type} [Fintype κ] (T : Set (κ → ℂ)) (a : κ → ℂ), (∀ v ∈ T, v ⬝ᵥ a = 0) →
      ∀ v ∈ Submodule.span ℂ T, v ⬝ᵥ a = 0 := fun T a h v boolean_component_weight => by
    induction boolean_component_weight using Submodule.span_induction with
    | mem v boolean_component_weight => exact h v boolean_component_weight
    | zero => simp
    | add u v _ _ a b => rw [add_dotProduct, a, b, add_zero]
    | smul c v _ a => rw [smul_dotProduct, a, smul_zero]
  have row : ∀ i, Function.extend e f 0 i ∈ (fun v => v ᵥ* (d • M)) '' S := fun i => by
    by_cases z : ∃ l, e l = i
    · obtain ⟨l, rfl⟩ := z
      rw [e.injective.extend_apply]; exact f1 l
    · rw [Function.extend_apply' _ _ _ z]
      exact ⟨0, ⟨zero_vecMul _, fun _ => integrable_zero_2⟩, zero_vecMul _⟩
  refine ⟨of (Function.extend e f 0), fun i j => ?_, fun a => ⟨fun ⟨c, hc⟩ => funext fun i => ?_, fun z => ?_⟩⟩
  · obtain ⟨v, boolean_component_weight, e⟩ := row i
    have := linear_combination_of_evaluations (B' := r) Finset.univ (fun _ => 1) (fun l => v l * (d * M l j)) (fun l _ => mul (boolean_component_weight.2 l) (hd (l, j))) (by
      simp only [Int.cast_one, abs_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      linarith [Real.add_one_le_exp (r : ℝ)])
    rw [of_apply, ← e]
    simp only [Int.cast_one, one_mul] at this
    refine mono this ?_
    have height_zero_real : (0 : ℝ) ≤ r := r.cast_nonneg
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left germ_valuation_axioms height_zero_real, mul_le_mul_of_nonneg_left germ_valuation_axioms (mul_nonneg height_zero_real height_zero_real)]
  · obtain ⟨v, boolean_component_weight, e⟩ := row i
    refine (congrArg (· ⬝ᵥ a) e).symm.trans ?_
    rw [← dotProduct_mulVec, smul_mulVec, hc, dotProduct_smul, dotProduct_mulVec, boolean_component_weight.1, zero_dotProduct, smul_zero]
    rfl
  · by_contra hc
    obtain ⟨φ, eval_alg_hom, alg_hom_def⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := LinearMap.range M'.mulVecLin) (x := M *ᵥ a)
      (fun ⟨c, e⟩ => hc ⟨c, e.symm⟩) inferInstance
    obtain ⟨u, rfl⟩ := (dotProductEquiv ℂ ρ).surjective φ
    refine eval_alg_hom (sp S _ (fun v boolean_component_weight => (smul_eq_zero_iff_right d0).1 ?_) u (H u (dotProduct_eq_zero _ fun c => ?_)))
    · rw [← dotProduct_smul, ← smul_mulVec, dotProduct_mulVec]
      refine sp _ a ?_ _ (f2.ge (Submodule.subset_span ⟨v, boolean_component_weight, rfl⟩))
      rintro _ ⟨l, rfl⟩
      rw [← e.injective.extend_apply f 0 l]; exact congrFun z (e l)
    · rw [← dotProduct_mulVec]
      exact alg_hom_def.le (Submodule.mem_map_of_mem ⟨c, rfl⟩)

theorem nat_poly_bound_growth_bound_predicates {X : ℝ} (h : 2 ≤ X) (K c : ℕ) : K * X ^ c + 1 ≤ X ^ (c + K) := by
  have a : 1 ≤ X ^ c := one_le_pow₀ (by linarith)
  have b : (K : ℝ) + 1 ≤ X ^ K := le_trans (by exact_mod_cast Nat.succ_le_of_lt K.lt_two_pow_self) (pow_le_pow_left₀ zero_le_two h K)
  rw [pow_add]; nlinarith

variable {ι σ : Type} {X : ι → ℝ} (hX : ∀ i, 2 ≤ X i)
include hX
theorem up {c c' : ℕ} (e : c ≤ c') {i} (h : bounded_rational_scaling (X i ^ c) x) : bounded_rational_scaling (X i ^ c') x :=
  integral_monotone_bound h (pow_le_pow_right₀ (by linarith [hX i]) e)
def symplectic_change_of_basis : Subring (ι → ℂ) where
  carrier := {z | ∃ c : ℕ, ∀ i, bounded_rational_scaling (X i ^ c) (z i)}
  zero_mem' := ⟨0, fun _ => integral_of_nonneg_bound integrable_zero_2 (by simp)⟩
  one_mem' := ⟨0, fun _ => integral_of_nonneg_bound (mono one_2 (by simp)) (by simp)⟩
  neg_mem' := fun ⟨c, h⟩ => ⟨c, fun i => anti_commute_lift (h i)⟩
  add_mem' := fun ⟨c, h⟩ ⟨c', h'⟩ => ⟨c + c' + 2, fun i => integral_monotone_bound (integral_add_strict (up hX (Nat.le_add_right c c') (h i))
    (up hX (Nat.le_add_left c' c) (h' i))) (by have := nat_poly_bound_growth_bound_predicates (hX i) 2 (c + c'); push_cast at this; linarith)⟩
  mul_mem' := fun ⟨c, h⟩ ⟨c', h'⟩ => ⟨c + c' + 2, fun i => integral_monotone_bound (coercion_mul_is_mul (up hX (Nat.le_add_right c c') (h i))
    (up hX (Nat.le_add_left c' c) (h' i))) (by have := nat_poly_bound_growth_bound_predicates (hX i) 2 (c + c'); push_cast at this; linarith)⟩
theorem inverse_in_admissible_set {z : ι → ℂ} (h : z ∈ symplectic_change_of_basis hX) : z⁻¹ ∈ symplectic_change_of_basis hX := h.imp fun _ h i => ultraproduct_inv (h i)
theorem equiv_extension_preserves_injectivity {κ : Type} [Finite κ] (z : κ → ι → ℂ) (h : ∀ k, z k ∈ symplectic_change_of_basis hX) : ∃ c : ℕ, ∀ k i, bounded_rational_scaling (X i ^ c) (z k i) := by
  choose c hc using h
  obtain ⟨b, hb⟩ := Finite.exists_le c
  exact ⟨b, fun k i => up hX (hb k) (hc k i)⟩
theorem uniform_root_exponent_bound {S : Type} [CommRing S] (u : ι → S →+* ℂ) (hu : ∀ s, (fun i => u i s) ∈ symplectic_change_of_basis hX) (P : Polynomial S) :
    ∃ c : ℕ, ∀ i x, P.map (u i) ≠ 0 → P.eval₂ (u i) x = 0 → bounded_rational_scaling (X i ^ c) x := by
  obtain ⟨c, hc⟩ := equiv_extension_preserves_injectivity hX (fun (j : Fin (P.natDegree + 1)) i => u i (P.coeff j)) fun j => hu _
  exact ⟨_, fun i x P0 r => integral_monotone_bound (factorization_exponent_stability_result P0 (Nat.lt_succ_of_le Polynomial.natDegree_map_le)
    (fun j => by rw [Polynomial.coeff_map]; exact hc j i) (by rwa [Polynomial.IsRoot, Polynomial.eval_map])) (nat_poly_bound_growth_bound_predicates (hX i) _ c)⟩
theorem bounded_fn_constant (h : IsAlgebraic ℤ x) : (fun _ => x) ∈ symplectic_change_of_basis hX := by
  obtain ⟨P, P0, r⟩ := h
  exact (uniform_root_exponent_bound hX (fun _ => algebraMap ℤ ℂ) (fun s => intCast_mem _ s) P).imp fun c h i =>
    h i x ((Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 P0) r
omit hX

def co (ν : σ →₀ ℕ) : (ι → MvPowerSeries σ ℂ) →+ ι → ℂ := .mk' (fun f i => coeff ν (f i)) fun _ _ => funext fun _ => map_add _ _ _
variable [DecidableEq σ] (F : Subring (ι → ℂ))
theorem co_mul_vanishing (ν : σ →₀ ℕ) (a b : ι → MvPowerSeries σ ℂ) :
    co ν (a * b) = ∑ z ∈ Finset.HasAntidiagonal.antidiagonal ν, co z.1 a * co z.2 b := funext fun i => by
  rw [Finset.sum_apply]; exact coeff_mul _ _ _
theorem digit_weighted_with_piecewise_gamma {ν : σ →₀ ℕ} {z} (h : z ∈ Finset.HasAntidiagonal.antidiagonal ν) : z.1.degree + z.2.degree = ν.degree := by
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 h, map_add]
theorem monomial_coefficient_in_filter (ν μ : σ →₀ ℕ) {z : ι → ℂ} (h : z ∈ F) : co ν (fun i => monomial μ (z i)) ∈ F := by
  show (fun i => coeff ν (monomial μ (z i))) ∈ F
  simp only [coeff_monomial]
  split_ifs
  exacts [h, F.zero_mem]
variable (σ) in
def intertwining_matrix_structure_galois_transfer_and_transition_matrices (k : ℕ) : Subring (ι → MvPowerSeries σ ℂ) where
  carrier := {f | ∀ ν : σ →₀ ℕ, ν.degree < k → co ν f ∈ F}
  zero_mem' := fun _ _ => by rw [map_zero]; exact F.zero_mem
  one_mem' := fun ν _ => monomial_coefficient_in_filter F ν 0 F.one_mem
  neg_mem' := fun h ν e => by rw [map_neg]; exact F.neg_mem (h ν e)
  add_mem' := fun h h' ν e => by rw [map_add]; exact F.add_mem (h ν e) (h' ν e)
  mul_mem' := fun h h' ν e => by
    rw [co_mul_vanishing]
    exact sum_mem fun z hz => by have := digit_weighted_with_piecewise_gamma hz; exact F.mul_mem (h _ (by omega)) (h' _ (by omega))
variable {F} {k : ℕ} {a b : ι → MvPowerSeries σ ℂ}
theorem bounded_subring_monotone {k' : ℕ} (e : k ≤ k') (h : a ∈ intertwining_matrix_structure_galois_transfer_and_transition_matrices σ F k') : a ∈ intertwining_matrix_structure_galois_transfer_and_transition_matrices σ F k := fun ν l => h ν (l.trans_le e)
theorem monomial_in_bounded_subring (μ : σ →₀ ℕ) {z : ι → ℂ} (h : z ∈ F) : (fun i => monomial μ (z i)) ∈ intertwining_matrix_structure_galois_transfer_and_transition_matrices σ F k := fun ν _ => monomial_coefficient_in_filter F ν μ h
theorem constant_in_bounded_subring {z : ι → ℂ} (h : z ∈ F) : (fun i => C (z i)) ∈ intertwining_matrix_structure_galois_transfer_and_transition_matrices σ F k := monomial_in_bounded_subring 0 h
theorem product_bounded_subring_degree (h : a ∈ intertwining_matrix_structure_galois_transfer_and_transition_matrices σ F (k + 1)) (h0 : co 0 a = 0) (h' : b ∈ intertwining_matrix_structure_galois_transfer_and_transition_matrices σ F k) : a * b ∈ intertwining_matrix_structure_galois_transfer_and_transition_matrices σ F (k + 1) := fun ν e => by
  rw [co_mul_vanishing]
  refine sum_mem fun z hz => ?_
  have := digit_weighted_with_piecewise_gamma hz
  by_cases y : z.1 = 0
  · rw [y, h0, zero_mul]; exact F.zero_mem
  · have := mt (Finsupp.degree_eq_zero_iff _).1 y
    exact F.mul_mem (h _ (by omega)) (h' _ (by omega))
theorem product_coefficient_modulo_filter (h : a ∈ intertwining_matrix_structure_galois_transfer_and_transition_matrices σ F k) (h' : b ∈ intertwining_matrix_structure_galois_transfer_and_transition_matrices σ F k) {ν : σ →₀ ℕ} (h0 : ν ≠ 0) (e : ν.degree ≤ k) :
    co ν (a * b) - (co 0 a * co ν b + co ν a * co 0 b) ∈ F := by
  have s : ({(0, ν), (ν, 0)} : Finset _) ⊆ Finset.HasAntidiagonal.antidiagonal ν := by simp [Finset.insert_subset_iff]
  rw [co_mul_vanishing, ← Finset.sum_sdiff s, Finset.sum_pair fun e => h0 (congrArg Prod.snd e), add_sub_cancel_right]
  refine sum_mem fun z hz => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hz
  have := digit_weighted_with_piecewise_gamma h1
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at h1
  have : z.1.degree ≠ 0 := mt (Finsupp.degree_eq_zero_iff _).1 fun y => h2 (by simp [Prod.ext_iff, ← h1, y])
  have : z.2.degree ≠ 0 := mt (Finsupp.degree_eq_zero_iff _).1 fun y => h2 (by simp [Prod.ext_iff, ← h1, y])
  exact F.mul_mem (h _ (by omega)) (h' _ (by omega))
theorem pderiv_coefficient_shift (j : σ) (ν : σ →₀ ℕ) : co ν (fun i => pderiv j (a i)) = co (ν + Finsupp.single j 1) a * ((ν j + 1 : ℕ) : ι → ℂ) :=
  funext fun i => (coeff_pderiv _ _).trans (by rw [← Nat.cast_succ]; rfl)
theorem pderiv_preserves_bounded_subring (j : σ) (h : a ∈ intertwining_matrix_structure_galois_transfer_and_transition_matrices σ F (k + 1)) : (fun i => pderiv j (a i)) ∈ intertwining_matrix_structure_galois_transfer_and_transition_matrices σ F k := fun ν e => by
  rw [pderiv_coefficient_shift]
  exact F.mul_mem (h _ (by rw [map_add, Finsupp.degree_single]; omega)) (natCast_mem F _)
theorem pderiv_in_next_level (hF : ∀ z ∈ F, z⁻¹ ∈ F) (h0 : co 0 a ∈ F) (h : ∀ j, (fun i => pderiv j (a i)) ∈ intertwining_matrix_structure_galois_transfer_and_transition_matrices σ F k) :
    a ∈ intertwining_matrix_structure_galois_transfer_and_transition_matrices σ F (k + 1) := fun ν e => by
  by_cases z : ν = 0
  · exact z ▸ h0
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 z
  obtain ⟨ν, rfl⟩ : ∃ ν', ν = ν' + Finsupp.single j 1 :=
    ⟨_, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero hj))).symm⟩
  rw [map_add, Finsupp.degree_single] at e
  have := F.mul_mem (h j ν (by omega)) (hF _ (natCast_mem F (ν j + 1)))
  rw [pderiv_coefficient_shift] at this
  convert this using 1
  exact funext fun i => (mul_inv_cancel_right₀ (Nat.cast_ne_zero.2 (ν j).succ_ne_zero) _).symm

end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.p_adic_quotient_completion
