import Proofs.valuation_transfer_induction

set_option autoImplicit false
noncomputable section
open MvPolynomial Set derivation_frame_existence

namespace ideal_saturation_main_theorems.B.bounded_cardinality
section one
variable {N n c : ℕ} {A K : Type} [CommRing A] [Field K]

def pullback_section {R : Type} [CommRing R] (w : Fin (n + 1) → Fin N → R) (T : Fin (n + 1) → Fin N) : R := (Matrix.of fun a b => w a (T b)).det
def card_fin_func_bound {R : Type} [CommRing R] (φ : A →+* R) (x : Fin N → R) (G : Fin c → exponential_map_posdef N A) (κ : Fin c → Fin N) (μ : Fin (n + 1) → Fin N) : Fin (n + 1) → Fin N → R :=
  fun a j => eval₂ φ x (extended_jacobian_entry G κ (μ a) (X j))

theorem det_eval_naturality {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (φ : A →+* R) (x : Fin N → R) (G : Fin c → exponential_map_posdef N A) (κ : Fin c → Fin N) (μ T : Fin (n + 1) → Fin N) :
    f (pullback_section (card_fin_func_bound φ x G κ μ) T) = pullback_section (card_fin_func_bound (f.comp φ) (f ∘ x) G κ μ) T := by
  rw [pullback_section, RingHom.map_det]
  exact congrArg _ (Matrix.ext fun a b => eval₂_comp_left f φ x _)

theorem jacobi_trust_identity (cr : cramer_rule_determinant) (φ : A →+* K) (x : Fin N → K) (G : Fin c → exponential_map_posdef N A) {κ : Fin c → Fin N} {μ : Fin (n + 1) → Fin N} (inj : Function.Injective μ)
    (h : ∀ j, j ∉ range κ ↔ j ∈ range μ) (m0 : eval₂ φ x (det_update_col_def G id κ) ≠ 0) (w : Fin (n + 1) → Fin N → K) (t : ∀ a i, ∑ j, eval₂ φ x (pderiv j (G i)) * w a j = 0)
    (T : Fin (n + 1) → Fin N) : eval₂ φ x (det_update_col_def G id κ) ^ (n + 1) * pullback_section w T = pullback_section w μ * pullback_section (card_fin_func_bound φ x G κ μ) T := by
  have em : eval₂ φ x (det_update_col_def G id κ) = (Matrix.of fun i j => eval₂ φ x (pderiv (κ j) (G i))).det := RingHom.map_det (eval₂Hom φ x) _
  have G_i_w_is_eval : Function.Injective κ := fun a b e => by_contra fun u => m0 (em.trans (Matrix.det_zero_of_column_eq u fun i => by simp only [Matrix.of_apply, e]))
  have key : ∀ a j, eval₂ φ x (det_update_col_def G id κ) * w a j - ∑ b, w a (μ b) * card_fin_func_bound φ x G κ μ b j = 0 := fun a => by
    have off : ∀ j ∉ range κ, eval₂ φ x (det_update_col_def G id κ) * w a j - ∑ b, w a (μ b) * card_fin_func_bound φ x G κ μ b j = 0 := fun j u => by
      obtain ⟨b, rfl⟩ := (h j).1 u
      rw [Finset.sum_eq_single b (fun b' _ v => by rw [card_fin_func_bound, (cr N c A G κ _).2.2.1 _ u, ite_eq_right fun e => v (inj e).symm, eval₂_zero, mul_zero]) (by simp), card_fin_func_bound,
        (cr N c A G κ _).2.2.1 _ u, ite_eq_left rfl, mul_comm, sub_self]
    have z : ∀ b i, ∑ j, eval₂ φ x (pderiv j (G i)) * card_fin_func_bound φ x G κ μ b j = 0 := fun b i => by
      have := congrArg (eval₂Hom φ x) (((cr N c A G κ (μ b)).1 (G i)).symm.trans ((cr N c A G κ (μ b)).2.1 i))
      simpa only [map_sum, map_mul, map_zero, coe_eval₂Hom, card_fin_func_bound] using this
    have := Matrix.eq_zero_of_mulVec_eq_zero (em ▸ m0) (v := fun s => eval₂ φ x (det_update_col_def G id κ) * w a (κ s) - ∑ b, w a (μ b) * card_fin_func_bound φ x G κ μ b (κ s)) (funext fun i => by
      refine (Fintype.sum_of_injective κ G_i_w_is_eval _ (fun j => eval₂ φ x (pderiv j (G i)) * (eval₂ φ x (det_update_col_def G id κ) * w a j - ∑ b, w a (μ b) * card_fin_func_bound φ x G κ μ b j))
        (fun j u => mul_eq_zero_of_right _ (off j u)) fun _ => rfl).trans ?_
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm (eval₂ φ x (pderiv _ _))]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, t, z, mul_zero, Finset.sum_const_zero, sub_self, Pi.zero_apply])
    intro j
    by_cases u : j ∈ range κ
    · obtain ⟨s, rfl⟩ := u
      exact congrFun this s
    · exact off j u
  rw [pullback_section, pullback_section, pullback_section, ← Matrix.det_mul, ← Fintype.card_fin (n + 1) |> congrArg (eval₂ φ x (det_update_col_def G id κ) ^ ·), ← Matrix.det_smul]
  exact congrArg _ (Matrix.ext fun a b => sub_eq_zero.1 (key a (T b)))

theorem inj {l : Fin N} {S : Fin n → Fin N} {κ : Fin (N - (n + 1)) → Fin N} (le : n + 1 ≤ N) (h : ∀ i, i ∈ range κ ↔ i ≠ l ∧ i ∉ range S) :
    Function.Injective (Fin.cons l S : Fin (n + 1) → Fin N) ∧ ∀ j, j ∉ range κ ↔ j ∈ range (Fin.cons l S : Fin (n + 1) → Fin N) := by
  have a : ∀ j, j ∉ range κ ↔ j ∈ range (Fin.cons l S : Fin (n + 1) → Fin N) := fun j => by
    rw [h, Fin.range_cons, mem_insert_iff]
    tauto
  refine ⟨((Fintype.bijective_iff_surjective_and_card (Sum.elim (Fin.cons l S : Fin (n + 1) → Fin N) κ)).2 ⟨fun j => ?_, by simp [le]⟩).1.comp Sum.inl_injective, a⟩
  by_cases u : j ∈ range κ
  · exact u.elim fun s e => ⟨.inr s, e⟩
  · exact ((a j).1 u).elim fun s e => ⟨.inl s, e⟩

theorem main_existence_theorem_homogeneous_approximation_4 {r : ℕ} (M : Fin r × Fin n → Fin r × Fin n → K) (h : ∀ u v, u.1 ≠ v.1 → M u v = 0) : (Matrix.of M).det = ∏ i, (Matrix.of fun a b => M (i, a) (i, b)).det := by
  rw [← Matrix.det_blockDiagonal, ← Matrix.det_submatrix_equiv_self (Equiv.prodComm _ _)]
  refine congrArg _ (Matrix.ext fun ⟨a, i⟩ ⟨b, j⟩ => ?_)
  rcases eq_or_ne i j with rfl | u
  · exact (Matrix.blockDiagonal_apply_eq (fun i => Matrix.of fun a b => M (i, a) (i, b)) a b i).symm
  · exact (h _ _ u).trans (Matrix.blockDiagonal_apply_ne (fun i => Matrix.of fun a b => M (i, a) (i, b)) a b u).symm

variable {k : Type} [Field k] [Algebra k K]
def derivation_jacobian_matrix (D : Fin n → Derivation k K K) (x : Fin N → K) : Fin (n + 1) → Fin N → K := Fin.cons x fun a j => D a (x j)

theorem scale_gl_by_unit (D : Fin n → Derivation k K K) (x : Fin N → K) {l : Fin N} (x0 : x l ≠ 0) (S : Fin n → Fin N) :
    pullback_section (derivation_jacobian_matrix D x) (Fin.cons l S) = x l ^ (n + 1) * (Matrix.of fun a b => D a (x (S b) / x l)).det := by
  have a : (Matrix.of fun a b => D a (x (S b) / x l)).det = pullback_section (derivation_jacobian_matrix D fun j => x j / x l) (Fin.cons l S) := by
    rw [pullback_section, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    simp only [derivation_jacobian_matrix, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, div_self x0, Derivation.map_one_eq_zero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_mul]
    rfl
  rw [a, pullback_section, pullback_section, ← Fintype.card_fin (n + 1) |> congrArg (x l ^ ·), ← Matrix.det_smul]
  refine Matrix.det_eq_of_forall_row_eq_smul_add_const (Fin.cons 0 fun a => D a (x l) / x l) 0 rfl fun a b => ?_
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  generalize (Fin.cons l S : Fin (n + 1) → Fin N) b = j
  cases a using Fin.cases with
  | zero => simp [derivation_jacobian_matrix, mul_div_cancel₀ _ x0]
  | succ a =>
    have := (D a).leibniz (x l) (x j / x l)
    rw [mul_div_cancel₀ _ x0, smul_eq_mul, smul_eq_mul] at this
    simp only [derivation_jacobian_matrix, Fin.cons_succ, Fin.cons_zero, this]
    field_simp

theorem theta_eq_zero_on_span (D : Fin n → Derivation k K K) (φ : A →+* K) (h : ∀ a c, D a (φ c) = 0) (x : Fin N → K) {f : exponential_map_posdef N A} {d : ℕ} (hf : f.IsHomogeneous d) (z : eval₂ φ x f = 0)
    (a : Fin (n + 1)) : ∑ j, eval₂ φ x (pderiv j f) * derivation_jacobian_matrix D x a j = 0 := by
  cases a using Fin.cases with
  | zero =>
    have := congrArg (eval₂Hom φ x) hf.sum_X_mul_pderiv
    simp only [map_sum, map_mul, map_nsmul, coe_eval₂Hom, eval₂_X, z, smul_zero] at this
    exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans this
  | succ a =>
    have e : ∀ g : exponential_map_posdef N A, ∑ j, eval₂ φ x (pderiv j g) * D a (x j) = D a (eval₂ φ x g) := fun g => by
      induction g using MvPolynomial.induction_on with
      | C b => simp [h]
      | add p q hp hq => simp only [map_add, eval₂_add, add_mul, Finset.sum_add_distrib, hp, hq]
      | mul_X p i hp =>
        simp only [Derivation.leibniz, smul_eq_mul, eval₂_add, eval₂_mul, eval₂_X, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hp]
        rw [Finset.sum_eq_single i (fun j _ u => by rw [pderiv_X_of_ne u.symm, eval₂_zero, zero_mul]) (by simp), pderiv_X_self, eval₂_one, one_mul]
    exact (e f).trans (by rw [z, map_zero])

theorem successor_via (φ : A →+* K) {f : exponential_map_posdef N A} {d : ℕ} (h : f.IsHomogeneous d) (t : K) (x : Fin N → K) : eval₂ φ (t • x) f = t ^ d * eval₂ φ x f := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α m => ?_
  have : ∑ i ∈ α.support, α i = d := by simpa [Finsupp.weight_apply, Finsupp.sum] using h (mem_support_iff.1 m)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring

theorem mul_mem_pow_subgroup {B J : Type} [CommRing B] (f : A →+* B) (G : J → exponential_map_posdef N A) (ι : Fin c → J) (κ : Fin c → Fin N) : det_update_col_def (span_2 f G) ι κ = map f (det_update_col_def G ι κ) := by
  rw [det_update_col_def, det_update_col_def, RingHom.map_det]
  exact congrArg _ (Matrix.ext fun a b => pderiv_map)

theorem bool_generator {I : Type} [Fintype I] (B : I → ℝ) (c : I → ℕ) : ∃ (B' : ℝ) (c' : ℕ), ∀ T : ℝ, 1 ≤ T → 0 ≤ B' * T ^ c' ∧ ∀ i, B i * T ^ c i ≤ B' * T ^ c' :=
  ⟨∑ i, |B i|, ∑ i, c i, fun T h => ⟨by positivity, fun i => mul_le_mul ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
    (pow_le_pow_right₀ h (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))) (by positivity) (by positivity)⟩⟩

theorem fin {u m a μ a' b b' : ℂ} {t B : ℝ} (m0 : m ≠ 0) (h1 : m * a = μ * a') (h2 : m * b = μ * b') (l : ‖b‖ ≤ t) (t0 : 0 < t) (e_base_sequence : 0 ≤ B) (h : ‖u * a'‖ * t ≤ B * ‖b'‖) : ‖u * a‖ ≤ B := by
  refine le_of_mul_le_mul_right (le_of_mul_le_mul_left ?_ (norm_pos_iff.2 m0)) t0
  calc ‖m‖ * (‖u * a‖ * t) = ‖μ‖ * (‖u * a'‖ * t) := by rw [← mul_assoc, ← mul_assoc, ← norm_mul, ← norm_mul, mul_left_comm, h1, mul_left_comm]
    _ ≤ ‖μ‖ * (B * ‖b'‖) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = ‖m‖ * (B * ‖b‖) := by rw [mul_left_comm, ← norm_mul, ← h2, norm_mul, mul_left_comm]
    _ ≤ _ := by gcongr
end one
section two
variable {k K : Type} [Field k] [Field K] [Algebra k K]
theorem valuation_to_complex_growth_bound (dom : bounded_integral_family_bilinear_form_shift_operator) [Algebra k ℂ] {R ι κ : Type} [CommRing R] [Algebra k R] [Finite ι] [Finite κ] (ρ : R →ₐ[k] K) (y : ι → R) (f : R) (g : κ → R)
    (h : ∀ O : ValuationSubring K, Over k O → (∀ i, ρ (y i) ∈ O) → ∃ j, O.valuation (ρ f) ≤ O.valuation (ρ (g j))) :
    ∃ (B : ℝ) (c : ℕ), ∀ (χ : R →ₐ[k] ℂ) (T : ℝ), (∀ q, ρ q = 0 → χ q = 0) → 1 ≤ T → (∀ i, ‖χ (y i)‖ ≤ T) → ∃ j, ‖χ f‖ ≤ B * T ^ c * ‖χ (g j)‖ := by
  obtain ⟨B, c, hB⟩ := dom k K ι κ _ _ _ h
  refine ⟨B, c, fun χ T z T1 hT => ?_⟩
  obtain ⟨φ, e⟩ : ∃ φ : ρ.range →ₐ[k] ℂ, ∀ q, φ (ρ.rangeRestrict q) = χ q :=
    ⟨AlgHom.liftOfSurjective _ ρ.rangeRestrict_surjective χ fun q u => z q (congrArg Subtype.val u), fun q => AlgHom.liftOfSurjective_apply _ _ _ _ q⟩
  simpa only [e] using hB ρ.range φ (fun i => ρ.rangeRestrict (y i)) (ρ.rangeRestrict f) (fun j => ρ.rangeRestrict (g j)) T (fun _ => rfl) rfl (fun _ => rfl) T1 (by simpa only [e] using hT)

theorem exponential_weight_set (nonunit_shift_preserves_nonunit : local_ring_unit_property) {N n d r p : ℕ} {E A J : Type} [Field E] [CommRing A] [Fintype J] [Algebra E K] {f : A →+* E} {G : J → exponential_map_posdef N A} {x : Fin r → Fin N → K}
    {D : Fin p ⊕ Fin r × Fin n → Derivation k K K} {ω : K} (fiber_over_set : homogeneous_system_with_derivations d (span_2 f G) x D ω) (G_composition : homogeneous_effective_property n d 0 0 G) {O : ValuationSubring K} (hO : ∀ a, (algebraMap E K).comp f a ∈ O)
    (int : valuation_bound_property_ambient_hypotheses_valuation_transfer (algebraMap E K) (span_2 f G) x D 1 ω O) {t : Fin r → K} (t0 : ∀ i, t i ≠ 0) (s : Fin r → Fin N) : ∃ T : Fin r → Fin (n + 1) → Fin N,
      O.valuation (ω * ∏ i, (t i • x i) (s i) ^ (n + 1)) ≤ O.valuation (∏ i, pullback_section (derivation_jacobian_matrix (fun a => D (.inr (i, a))) (t i • x i)) (T i)) := by
  choose l hl using fun i => @Finite.exists_max _ _ _ ⟨s i⟩ _ fun j => O.valuation (x i j)
  have x0 : ∀ i, x i (l i) ≠ 0 := fun i e => (fiber_over_set.on i).1 (funext fun j => O.valuation.zero_iff.1 (le_zero_iff.1 ((hl i j).trans_eq (by rw [e, map_zero]))))
  have m : ∀ i j, x i j / x i (l i) ∈ O := fun i j => (O.valuation_le_one_iff _).1 (by rw [map_div₀]; exact div_le_one_of_le₀ (hl i j) zero_le)
  have ev : ∀ i (g : exponential_map_posdef N A), O.subtype (eval₂ (((algebraMap E K).comp f).codRestrict O hO) (fun j => ⟨_, m i j⟩) g) = eval₂ (algebraMap E K) ((x i (l i))⁻¹ • x i) (map f g) := fun i g =>
    (eval₂_comp_left _ _ _ _).trans ((congrArg (eval₂ _ · g) (funext fun j => div_eq_inv_mul _ _)).trans (eval₂_map f _ (algebraMap E K) g).symm)
  obtain ⟨h1, -, e, γ, can⟩ := G_composition
  choose S ι κ _ u c using fun i => nonunit_shift_preserves_nonunit N n 0 0 e d A O J (((algebraMap E K).comp f).codRestrict O hO) G γ (l i) (fun j => ⟨_, m i j⟩) h1 can (Subtype.ext (div_self (x0 i))) fun j =>
    Subtype.ext ((ev i _).trans ((successor_via _ ((h1 j).map f) _ _).trans (mul_eq_zero_of_right _ ((fiber_over_set.on i).2 _ (Ideal.subset_span ⟨j, rfl⟩)))))
  have a := int l S ι κ fun i => ⟨c i, x0 i, m i, by rw [mul_mem_pow_subgroup, ← ev]; exact (O.valuation_eq_one_iff _).1 (u i)⟩
  rw [pow_one, main_existence_theorem_homogeneous_approximation_4 _ fun u v w => by rw [Derivation.leibniz_div, fiber_over_set.main_existence_theorem_homogeneous_approximation_4 u _ _ w, fiber_over_set.main_existence_theorem_homogeneous_approximation_4 u _ _ w, smul_zero, smul_zero, sub_zero, smul_zero]] at a
  refine ⟨fun i => Fin.cons (l i) (S i), ?_⟩
  rw [Finset.prod_congr rfl fun i _ => scale_gl_by_unit _ (t i • x i) (mul_ne_zero (t0 i) (x0 i)) (S i), Finset.prod_mul_distrib, map_mul, map_mul, mul_comm, map_prod, map_prod]
  refine mul_le_mul' (Finset.prod_le_prod fun i _ => ?_) (a.trans_eq (congrArg _ (Finset.prod_congr rfl fun i _ => congrArg _ (Matrix.ext fun a b => congrArg _ (mul_div_mul_left _ _ (t0 i)).symm))))
  simp only [Pi.smul_apply, smul_eq_mul, map_pow, map_mul]
  exact pow_le_pow_left' (mul_le_mul' le_rfl (hl i _)) _

variable {σ : monomial_kind} {A : Type} [CommRing A] [Algebra k A] (P : algebraic_patch_data σ A) (β : Fin σ.q)
def block_map : Option (Fin σ.r × Fin σ.N) → exponential_map_posdef σ.N' A := fun s => s.elim (P.u β) fun v => P.ψ β v.1 v.2
def sq_2 (φ : A →ₐ[k] K) (w : Fin σ.N' → K) : MvPolynomial (Option (Fin σ.r × Fin σ.N)) A →ₐ[k] K :=
  aevalTower φ fun s => eval₂ (φ : A →+* K) w (block_map P β s) / eval₂ (φ : A →+* K) w (P.h β)
variable (φ : A →ₐ[k] K) (w : Fin σ.N' → K)
theorem tower_hom_comp_constants_is_phi : (sq_2 P β φ w).toRingHom.comp C = (φ : A →+* K) := RingHom.ext fun _ => aevalTower_C _ _ _
theorem tower_hom_on_variables (i : Fin σ.r) : ((sq_2 P β φ w).toRingHom ∘ fun j => X (some (i, j))) = P.scaled_y0 (φ : A →+* K) β w i := funext fun _ => aevalTower_X _ _ _
theorem tower_hom_eval2_substitution (i : Fin σ.r) (f : exponential_map_posdef σ.N A) : sq_2 P β φ w (eval₂ C (fun j => X (some (i, j))) f) = eval₂ (φ : A →+* K) (P.scaled_y0 (φ : A →+* K) β w i) f :=
  (eval₂_comp_left (sq_2 P β φ w).toRingHom C (fun j => X (some (i, j))) f).trans (by rw [tower_hom_comp_constants_is_phi, tower_hom_on_variables])
theorem tower_hom_jacobian_product {c : ℕ} (G : Fin σ.r → Fin c → exponential_map_posdef σ.N A) (κ : Fin σ.r → Fin c → Fin σ.N) (μ T : Fin σ.r → Fin (σ.n + 1) → Fin σ.N) :
    sq_2 P β φ w (∏ i, pullback_section (card_fin_func_bound C (fun j => X (some (i, j))) (G i) (κ i) (μ i)) (T i)) = ∏ i, pullback_section (card_fin_func_bound (φ : A →+* K) (P.scaled_y0 (φ : A →+* K) β w i) (G i) (κ i) (μ i)) (T i) :=
  (map_prod _ _ _).trans (Finset.prod_congr rfl fun i _ => (det_eval_naturality (sq_2 P β φ w).toRingHom C (fun j => X (some (i, j))) (G i) (κ i) (μ i) (T i)).trans (by rw [tower_hom_comp_constants_is_phi, tower_hom_on_variables]))
theorem tower_hom_none_variable_times_product (g : MvPolynomial (Option (Fin σ.r × Fin σ.N)) A) (s : Fin σ.r → Fin σ.N) : sq_2 P β φ w (X none * g * ∏ i, X (some (i, s i)) ^ (σ.n + 1)) =
    eval₂ (φ : A →+* K) w (P.u β) / eval₂ (φ : A →+* K) w (P.h β) * sq_2 P β φ w g * ∏ i, P.scaled_y0 (φ : A →+* K) β w i (s i) ^ (σ.n + 1) := by
  simp only [map_mul, map_prod, map_pow, sq_2, aevalTower_X]
  rfl
end two
def mollifier_structure_smooth_mollification : Prop := ∀ (k L A : Type) [Field k] [Field L] [CommRing A] [Algebra k L] [Algebra k ℂ] [Algebra k A] (σ : monomial_kind) (P : algebraic_patch_data σ A) β (j : A →ₐ[k] L) z (φ : A →ₐ[k] ℂ) w,
  (P.h β).IsHomogeneous σ.e → (∀ s, (block_map P β s).IsHomogeneous σ.e) → eval₂ (j : A →+* L) z (P.h β) ≠ 0 → eval₂ (φ : A →+* ℂ) w (P.h β) ≠ 0 →
    (∀ f m, f.IsHomogeneous m → eval₂ (j : A →+* L) z f = 0 → eval₂ (φ : A →+* ℂ) w f = 0) → ∀ Q, sq_2 P β j z Q = 0 → sq_2 P β φ w Q = 0

theorem index_type_constructor (fs : property_finite_descent_ideal_saturation_main_theorems_2) (fourier_transform_sum_a_identity : derivation_axioms) (vanishing_lifting : coeff_in_support_range) (nonunit_shift_preserves_nonunit : local_ring_unit_property) (cr : cramer_rule_determinant) (kronecker_2 : mollifier_structure_smooth_mollification) (dom : bounded_integral_family_bilinear_form_shift_operator) : conditional_bounded_valuation_property_prop := by
  classical
  intro k E L J _ _ _ _ _ _ _ _ _ n r m p infinite_place_coefficient_data τ δ y A₀ η D ω hb hr hg N d N' d' q e' q' l S G x x₂ G' P P₂ z fiber_over_set hp hp₂
  clear hp₂
  have : CharZero k := (algebraMap k ℂ).charZero
  obtain ⟨T, theta_function_transformation_theta_function_analytic_lattice, hT⟩ := fs _ _ _ _ _ E _ G' hp.fg_implies_finite_span
  obtain ⟨T', t_prime, hT'⟩ := fs _ _ _ _ _ E _ G fiber_over_set.fg_implies_finite_span
  refine ⟨T ∪ T', theta_function_transformation_theta_function_analytic_lattice.union t_prime, fun A τ₁ y₁ G₁ galois_group_eq P₁ P₃ _ bounded_growth_subalgebra _ hy hG hG' hP _ ⟨⟨G₀, e₀, f₀⟩, int⟩ => ?_⟩
  have nat_log_eval : Function.Injective (A.val : A →+* E) := Subtype.val_injective
  have sum_is_type_fn := (hT A _ galois_group_eq nat_log_eval (fun t ht => ⟨⟨t, bounded_growth_subalgebra (.inl ht)⟩, rfl⟩) hG').2.1
  obtain ⟨h1, -, e₁, γ, can⟩ := hT' A _ G₁ nat_log_eval (fun t ht => ⟨⟨t, bounded_growth_subalgebra (.inr ht)⟩, rfl⟩) hG
  subst hP hG' e₀
  obtain ⟨j, hj⟩ : ∃ j : A →ₐ[k] L, (j : A →+* L) = (algebraMap E L).comp (A.val : A →+* E) := ⟨(IsScalarTower.toAlgHom k E L).comp A.val, rfl⟩
  have moment_generating_function {M : ℕ} (w : Fin M → L) (f : exponential_map_posdef M A) : eval₂ (algebraMap E L) w (map (A.val : A →+* E) f) = eval₂ (j : A →+* L) w f := hj ▸ eval₂_map _ _ _ _
  have kill : ∀ u c, D (.inr u) ((j : A →+* L) c) = 0 := fun u c => hj ▸ (((fourier_transform_sum_a_identity k L).2.2 E).2 p τ δ hb.basis hb.dual (D (.inr u)) c).trans
    (Finset.sum_eq_zero fun a _ => mul_eq_zero_of_right _ ((hg.dual (.inr u) (.inl a)).trans (ite_eq_right Sum.inr_ne_inl)))
  have p1 : ∀ (K : Type) [Field K] (φ : A →+* K) β w i, eval₂ φ w (P₁.h β) ≠ 0 → P₁.scaled_y0 φ β w i (l β i) = 1 := fun K _ φ β w i u =>
    (congrArg (eval₂ φ w · / _) (map_injective _ nat_log_eval ((hp.hom β).2.2 i).1)).trans (div_self u)
  have val : ∀ β, P₁.h β ≠ 0 → eval₂ (j : A →+* L) z (P₁.h β) ≠ 0 ∧ (∀ i, P₁.scaled_y0 (j : A →+* L) β z i = (x i (l β i))⁻¹ • x i) ∧ eval₂ (j : A →+* L) z (P₁.u β) / eval₂ (j : A →+* L) z (P₁.h β) *
      (Matrix.of fun u v : Fin r × Fin n => D (.inr u) (P₁.scaled_y0 (j : A →+* L) β z v.1 (S β v.1 v.2))).det = ω := fun β u => by
    have := hp.val β fun v => u (map_injective _ nat_log_eval (v.trans (map_zero _).symm))
    have e : (P₁.span_2 (A.val : A →+* E)).scaled_y0 (algebraMap E L) β z = P₁.scaled_y0 (j : A →+* L) β z := funext fun i => funext fun a => congrArg₂ _ (moment_generating_function _ _) (moment_generating_function _ _)
    rw [e] at this
    exact ⟨moment_generating_function z _ ▸ this.1, this.2.1, (congrArg (· * _) (congrArg₂ _ (moment_generating_function _ _) (moment_generating_function _ _))).symm.trans this.2.2⟩
  have ker : ∀ β (φ : A →ₐ[k] ℂ) w, is_pull_family (gen galois_group_eq) (φ : A →+* ℂ) w → eval₂ (φ : A →+* ℂ) w (P₁.h β) ≠ 0 → ∀ Q, sq_2 P₁ β j z Q = 0 → sq_2 P₁ β φ w Q = 0 := fun β φ w g kronecker_delta_index =>
    kronecker_2 k L A _ P₁ β j z φ w (.of_map nat_log_eval (hp.hom β).1) (by
      rintro (_ | s)
      exacts [.of_map nat_log_eval (hp.hom β).2.1, .of_map nat_log_eval (((hp.hom β).2.2 s.1).2 _)]) (val β fun u => kronecker_delta_index (by rw [u, eval₂_zero])).1 kronecker_delta_index fun f _ f1 pair_three_eq_not =>
        vanishing_lifting _ _ A E _ _ galois_group_eq f nat_log_eval sum_is_type_fn ((hp.build_monic_poly.2 _ _ (f1.map _)).2 ((moment_generating_function z f).trans pair_three_eq_not)) ℂ φ w g
  have on : ∀ β, P₁.h β ≠ 0 → ∀ i a, eval₂ (j : A →+* L) (P₁.scaled_y0 (j : A →+* L) β z i) (G₁ a) = 0 := fun β u i a => by
    rw [(val β u).2.1, successor_via _ (h1 a), ← moment_generating_function]
    exact mul_eq_zero_of_right _ ((fiber_over_set.on i).2 _ (Ideal.subset_span ⟨a, (congrFun hG a).symm⟩))
  have one : ∀ s : Fin q × (Fin r → Fin (n + 1) → Fin N) × (Fin r → Fin (N - (n + 1)) → J) × (Fin r → Fin (N - (n + 1)) → Fin N) × (Fin r → Fin N), ∃ (B : ℝ) (c : ℕ),
      ∀ (φ : A →ₐ[k] ℂ) w (R : ℝ), is_pull_family (gen galois_group_eq) (φ : A →+* ℂ) w → eval₂ (φ : A →+* ℂ) w (P₁.h s.1) ≠ 0 → 1 ≤ R → (∀ i, ‖φ (y₁ i)‖ ≤ R) →
        (∀ i, (Function.Injective (s.2.1 i) ∧ ∀ a, a ∉ range (s.2.2.2.1 i) ↔ a ∈ range (s.2.1 i)) ∧
          eval₂ (φ : A →+* ℂ) (P₁.scaled_y0 (φ : A →+* ℂ) s.1 w i) (det_update_col_def (G₁ ∘ s.2.2.1 i) id (s.2.2.2.1 i)) ≠ 0) → ∃ T : Fin r → Fin (n + 1) → Fin N,
        ‖eval₂ (φ : A →+* ℂ) w (P₁.u s.1) / eval₂ (φ : A →+* ℂ) w (P₁.h s.1) * (∏ i, pullback_section (card_fin_func_bound (φ : A →+* ℂ) (P₁.scaled_y0 (φ : A →+* ℂ) s.1 w i) (G₁ ∘ s.2.2.1 i) (s.2.2.2.1 i) (s.2.1 i))
          (Fin.cons (l s.1 i) (S s.1 i))) * ∏ i, P₁.scaled_y0 (φ : A →+* ℂ) s.1 w i (s.2.2.2.2 i) ^ (n + 1)‖ ≤
            B * R ^ c * ‖∏ i, pullback_section (card_fin_func_bound (φ : A →+* ℂ) (P₁.scaled_y0 (φ : A →+* ℂ) s.1 w i) (G₁ ∘ s.2.2.1 i) (s.2.2.2.1 i) (s.2.1 i)) (T i)‖ := by
    rintro ⟨β, μ, ι, κ, s⟩
    by_cases gt_implies_trivial_gt : P₁.h β ≠ 0 ∧ ∀ i, (Function.Injective (μ i) ∧ ∀ a, a ∉ range (κ i) ↔ a ∈ range (μ i)) ∧ eval₂ (j : A →+* L) (P₁.scaled_y0 (j : A →+* L) β z i) (det_update_col_def (G₁ ∘ ι i) id (κ i)) ≠ 0
    swap
    · exact ⟨0, 0, fun φ w R g kronecker_delta_index _ _ h => (gt_implies_trivial_gt ⟨fun u => kronecker_delta_index (by rw [u, eval₂_zero]), fun i => ⟨(h i).1, fun u => (h i).2
        ((tower_hom_eval2_substitution P₁ β φ w i _).symm.trans (ker β φ w g kronecker_delta_index _ ((tower_hom_eval2_substitution P₁ β j z i _).trans u)))⟩⟩).elim⟩
    obtain ⟨h0, gt_implies_trivial_gt⟩ := gt_implies_trivial_gt
    obtain ⟨v1, v2, v3⟩ := val β h0
    obtain ⟨B, c, hB⟩ := valuation_to_complex_growth_bound dom (sq_2 P₁ β j z) (fun i => C (y₁ i)) (X none * (∏ i, pullback_section (card_fin_func_bound C (fun a => X (some (i, a))) (G₁ ∘ ι i) (κ i) (μ i)) (Fin.cons (l β i) (S β i))) *
      ∏ i, X (some (i, s i)) ^ (n + 1)) (fun T : Fin r → Fin (n + 1) → Fin N => ∏ i, pullback_section (card_fin_func_bound C (fun a => X (some (i, a))) (G₁ ∘ ι i) (κ i) (μ i)) (T i)) fun O eigenvalue_bracket_orthogonality yo => by
        have h_y_in_o : ∀ i, algebraMap E L (y i) ∈ O := fun i => hy i ▸ (RingHom.congr_fun ((tower_hom_comp_constants_is_phi P₁ β j z).trans hj) (y₁ i)) ▸ yo i
        have t0 : ∀ i, (x i (l β i))⁻¹ ≠ 0 := fun i u => one_ne_zero ((p1 L _ β z i v1).symm.trans (by rw [v2, u, zero_smul, Pi.zero_apply]))
        obtain ⟨T, hT⟩ := exponential_weight_set nonunit_shift_preserves_nonunit fiber_over_set f₀ (fun a => Algebra.adjoin_induction (s := range y) (p := fun a _ => algebraMap E L a ∈ O) (fun _ ⟨i, e⟩ => e ▸ h_y_in_o i)
          (fun c => IsScalarTower.algebraMap_apply k E L c ▸ eigenvalue_bracket_orthogonality c) (fun _ _ _ _ a b => map_add (algebraMap E L) _ _ ▸ add_mem a b)
          (fun _ _ _ _ a b => map_mul (algebraMap E L) _ _ ▸ mul_mem a b) (hr.gen.le a.2)) (int O eigenvalue_bracket_orthogonality h_y_in_o) t0 s
        simp only [← v2] at hT
        refine ⟨T, ?_⟩
        rw [(tower_hom_none_variable_times_product P₁ β j z _ s).trans (congrArg (_ * · * _) (tower_hom_jacobian_product P₁ β j z _ κ μ _)), tower_hom_jacobian_product P₁ β j z _ κ μ T]
        have conditional_select := fun T : Fin r → Fin (n + 1) → Fin N => (Finset.prod_mul_distrib.symm.trans (Finset.prod_congr rfl fun i (_ : i ∈ Finset.univ) =>
          jacobi_trust_identity cr _ _ _ (gt_implies_trivial_gt i).1.1 (gt_implies_trivial_gt i).1.2 (gt_implies_trivial_gt i).2 _ (fun a b => theta_eq_zero_on_span (fun a => D (.inr (i, a))) _ (fun a => kill _) _ (h1 _) (on β h0 i (ι i b)) a) (T i))).trans Finset.prod_mul_distrib
        rw [main_existence_theorem_homogeneous_approximation_4 _ fun u v w => by rw [v2, Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, Derivation.leibniz_div, fiber_over_set.main_existence_theorem_homogeneous_approximation_4 u _ _ w, fiber_over_set.main_existence_theorem_homogeneous_approximation_4 u _ _ w, smul_zero, smul_zero, sub_zero, smul_zero],
          Finset.prod_congr rfl fun i _ => ((scale_gl_by_unit (fun a => D (.inr (i, a))) _ ((p1 L _ β z i v1).trans_ne one_ne_zero) (S β i)).trans (by
            simp only [p1 L _ β z i v1, one_pow, one_mul, div_one])).symm] at v3
        have nat_index_eq := conditional_select fun i => Fin.cons (l β i) (S β i)
        have mu_is_nonzero := left_ne_zero_of_mul (nat_index_eq ▸ mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero (n + 1) (gt_implies_trivial_gt i).2) (right_ne_zero_of_mul (v3 ▸ hg.ne)))
        refine le_of_mul_le_mul_left ?_ ((O.valuation.pos_iff).2 mu_is_nonzero)
        rw [← map_mul, ← map_mul, ← conditional_select T, ← mul_assoc, mul_left_comm, ← nat_index_eq, mul_left_comm, v3, mul_assoc, map_mul, map_mul O.valuation (∏ i, _ ^ (n + 1))]
        exact mul_le_mul' le_rfl hT
    refine ⟨B, c, fun φ w R g kronecker_delta_index good_pair_condition_algebraic_independence_heights_3 hR _ => (hB (sq_2 P₁ β φ w) R (ker β φ w g kronecker_delta_index) good_pair_condition_algebraic_independence_heights_3 fun i => (congrArg norm (RingHom.congr_fun (tower_hom_comp_constants_is_phi P₁ β φ w) (y₁ i))).trans_le (hR i)).imp fun T h => ?_⟩
    rwa [(tower_hom_none_variable_times_product P₁ β φ w _ s).trans (congrArg (_ * · * _) (tower_hom_jacobian_product P₁ β φ w _ κ μ _)), tower_hom_jacobian_product P₁ β φ w _ κ μ T] at h
  choose B c hB using one
  obtain ⟨B', c', hu⟩ := bool_generator B c
  refine ⟨B', c', fun φ R good_pair_condition_algebraic_independence_heights_3 hR w g β kronecker_delta_index v ratio_le_sum_cross => ?_⟩
  have z0 : ∀ i a, eval₂ (φ : A →+* ℂ) (P₁.scaled_y0 (φ : A →+* ℂ) β w i) (G₁ a) = 0 := fun i a =>
    (tower_hom_eval2_substitution P₁ β φ w i _).symm.trans (ker β φ w g kronecker_delta_index _ ((tower_hom_eval2_substitution P₁ β j z i _).trans (on β (fun u => kronecker_delta_index (by rw [u, eval₂_zero])) i a)))
  have n0 : ∀ i, P₁.scaled_y0 (φ : A →+* ℂ) β w i ≠ 0 := fun i u => one_ne_zero ((p1 ℂ _ β w i kronecker_delta_index).symm.trans (congrFun u _))
  choose S₀ ι κ _ u cp using fun i => nonunit_shift_preserves_nonunit N n 0 0 e₁ d A ℂ J (φ : A →+* ℂ) G₁ γ (l β i) _ h1 can (p1 ℂ _ β w i kronecker_delta_index) (z0 i)
  have le : Fin r → n + 1 ≤ N := fun i => by
    obtain ⟨b, -, li, -⟩ := can.2 ℂ (φ : A →+* ℂ) _ (n0 i) (Ideal.span_le.2 (range_subset_iff.2 (z0 i)) : gen G₁ ≤ RingHom.ker (eval₂Hom _ _))
    simpa using li.fintype_card_le_finrank
  choose s hs using fun i => @Finite.exists_max _ _ _ ⟨l β i⟩ _ fun a => ‖P₁.scaled_y0 (φ : A →+* ℂ) β w i a‖
  obtain ⟨T, h⟩ := hB ⟨β, fun i => Fin.cons (l β i) (S₀ i), ι, κ, s⟩ φ w R g kronecker_delta_index good_pair_condition_algebraic_independence_heights_3 hR fun i => ⟨inj (le i) (cp i), (u i).ne_zero⟩
  have conditional_select := fun T : Fin r → Fin (n + 1) → Fin N => (Finset.prod_mul_distrib.symm.trans (Finset.prod_congr rfl fun i (_ : i ∈ Finset.univ) =>
    jacobi_trust_identity cr _ _ (G₁ ∘ ι i) (inj (le i) (cp i)).1 (inj (le i) (cp i)).2 (u i).ne_zero (v i) (fun a b => (ratio_le_sum_cross i).1 a _ (Ideal.subset_span ⟨_, rfl⟩)) (T i))).trans Finset.prod_mul_distrib
  refine fin (t := ∏ i, ‖P₁.scaled_y0 (φ : A →+* ℂ) β w i‖ ^ (n + 1)) (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (u i).ne_zero) (conditional_select fun i => Fin.cons (l β i) (S β i)) (conditional_select T)
    ((norm_prod _ _).trans_le (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (ratio_le_sum_cross i).2 (T i))) (Finset.prod_pos fun i _ => pow_pos (norm_pos_iff.2 (n0 i)) _) (hu R good_pair_condition_algebraic_independence_heights_3).1
    (le_trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (norm_mul _ _).symm) (h.trans (mul_le_mul_of_nonneg_right ((hu R good_pair_condition_algebraic_independence_heights_3).2 _) (norm_nonneg _))))
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (hs i)) _).trans_eq (norm_pow _ _).symm

end ideal_saturation_main_theorems.B.bounded_cardinality
