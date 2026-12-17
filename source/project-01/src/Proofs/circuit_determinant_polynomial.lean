module
public import Proofs.homogeneous_determinant_expansion
public import Proofs.symmetric_matrix_determinant_height

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.determinant_span_membership

open Matrix MvPolynomial

abbrev extended_index_type_height_bound_main_4 (g : ℕ) (τ : Type) := Fin (g ^ 2) × Bool × τ × Bool

variable {F E τ κ : Type} [Field F] [Fintype E] [DecidableEq E] [Fintype τ] [DecidableEq τ] {g : ℕ}
  (H : E → Fin g → F) (B : τ → Matrix (Fin g) (Fin g) F) (t₀ t₁ : τ)

def bool_filter_set : Finset Bool := if t₁ = t₀ then {false} else Finset.univ

def var_generator (j : Fin (g ^ 2)) (b : Bool) (e e' : E) (t s : τ) : MvPolynomial (extended_index_type_height_bound_main_4 g τ × Fin g) F :=
  if b then
    if t = t₀ then ∑ i, C ((H e ᵥ* B s) i) * X ((j, true, t, true), i)
    else if t = t₁ then ∑ i, C ((H e' ᵥ* B s) i) * X ((j, true, t, true), i)
    else ∑ i, ∑ i', X ((j, true, t, false), i) * C (B s i i') * X ((j, true, t, true), i')
  else
    if t = t₀ then C (H e ⬝ᵥ B s *ᵥ H e')
    else ∑ i, ∑ i', X ((j, false, t, false), i) * C (B s i i') * X ((j, false, t, true), i')

def eval_2 (e e' : E) : MvPolynomial (extended_index_type_height_bound_main_4 g τ × Fin g) F :=
  ∑ j, ∑ b ∈ bool_filter_set t₀ t₁, (Matrix.of fun s t => var_generator H B t₀ t₁ j b e e' t s).det

def action_2 {T : Type} [CommRing T] (x : extended_index_type_height_bound_main_4 g τ → E → T) (j : Fin (g ^ 2)) (b : Bool) (e e' : E) (t : τ)
    (p : E × E) : T :=
  if b then
    if t = t₀ then (if p.1 = e then x (j, true, t, true) p.2 else 0)
    else if t = t₁ then (if p.1 = e' then x (j, true, t, true) p.2 else 0)
    else x (j, true, t, false) p.1 * x (j, true, t, true) p.2
  else
    if t = t₀ then (if p = (e, e') then 1 else 0)
    else x (j, false, t, false) p.1 * x (j, false, t, true) p.2

theorem gate_eval_commutes_with_ring_hom {T T' expressible_with_equality_constraint : Type} [CommRing T] [CommRing T'] [FunLike expressible_with_equality_constraint T T'] [RingHomClass expressible_with_equality_constraint T T'] (φ : expressible_with_equality_constraint)
    (x : extended_index_type_height_bound_main_4 g τ → E → T)
    (j : Fin (g ^ 2)) (b : Bool) (e e' : E) (t : τ) (p : E × E) :
    φ (action_2 t₀ t₁ x j b e e' t p) = action_2 t₀ t₁ (fun a e => φ (x a e)) j b e e' t p := by
  unfold action_2; split_ifs <;> simp

def indicator_map (ε : extended_index_type_height_bound_main_4 g τ → κ) (e e' : E) : MvPolynomial ((κ × E) ⊕ (τ → E × E)) ℤ :=
  ∑ j, ∑ b ∈ bool_filter_set t₀ t₁, ∑ q : τ → E × E,
    (∏ t, action_2 t₀ t₁ (fun a e => X (Sum.inl (ε a, e))) j b e e' t (q t)) * X (Sum.inr q)

def kaehler_lift_from_P : MvPolynomial ((κ × E) ⊕ (τ → E × E)) ℤ →+* MvPolynomial (κ × E) F :=
  (MvPolynomial.map (aeval (height_correction_term_height_correction_bilinear_congruence B H)).toRingHom).comp (sumAlgEquiv ℤ (κ × E) (τ → E × E)).toRingHom

theorem sum_swap_fintype {R A A' Z Z' : Type} [AddCommMonoid R] [Fintype A] [Fintype A'] [Fintype Z] [Fintype Z']
    (f : A → A' → Z → Z' → R) :
    ∑ i, ∑ i', ∑ a, ∑ b, f i i' a b = ∑ a, ∑ b, ∑ i, ∑ i', f i i' a b := by
  calc ∑ i, ∑ i', ∑ a, ∑ b, f i i' a b = ∑ i, ∑ a, ∑ b, ∑ i', f i i' a b :=
        Finset.sum_congr rfl fun i _ => by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ i, ∑ i', f i i' a b := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

def extended_substitution_polynomial (ε : extended_index_type_height_bound_main_4 g τ → κ) (v : extended_index_type_height_bound_main_4 g τ × Fin g) : MvPolynomial (κ × E) F :=
  ∑ a, C (H a v.2) * X (ε v.1, a)

theorem gate_polynomial_aeval_identity (ε : extended_index_type_height_bound_main_4 g τ → κ) (j : Fin (g ^ 2)) (b : Bool) (e e' : E) (t s : τ) :
    aeval (extended_substitution_polynomial H ε) (var_generator H B t₀ t₁ j b e e' t s) =
      ∑ p : E × E, action_2 t₀ t₁ (fun a e => (X (ε a, e) : MvPolynomial (κ × E) F)) j b e e' t p *
        C (H p.1 ⬝ᵥ B s *ᵥ H p.2) := by
  classical
  have lin : ∀ (a : extended_index_type_height_bound_main_4 g τ) (u : E), aeval (extended_substitution_polynomial H ε) (∑ i, C ((H u ᵥ* B s) i) * X (a, i)) =
      ∑ p : E × E, (if p.1 = u then (X (ε a, p.2) : MvPolynomial (κ × E) F) else 0) *
        C (H p.1 ⬝ᵥ B s *ᵥ H p.2) := by
    intro a u
    rw [Fintype.sum_prod_type, Finset.sum_eq_single u (fun b _ hb => by simp [hb]) (by simp)]
    dsimp only
    simp only [if_true]
    simp only [map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, extended_substitution_polynomial, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [dotProduct_mulVec, dotProduct, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]; ring
  have product_upper_set : ∀ a a' : extended_index_type_height_bound_main_4 g τ, aeval (extended_substitution_polynomial H ε)
      (∑ i, ∑ i', X (a, i) * C (B s i i') * X (a', i')) =
      ∑ p : E × E, (X (ε a, p.1) * X (ε a', p.2) : MvPolynomial (κ × E) F) * C (H p.1 ⬝ᵥ B s *ᵥ H p.2) := by
    intro a a'
    rw [Fintype.sum_prod_type]
    simp only [map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, extended_substitution_polynomial]
    have hL : ∀ i i', (∑ u, C (H u i) * X (ε a, u)) * C (B s i i') * (∑ u', C (H u' i') * X (ε a', u')) =
        ∑ u, ∑ u', (X (ε a, u) * X (ε a', u') : MvPolynomial (κ × E) F) *
          (C (H u i) * (C (B s i i') * C (H u' i'))) := by
      intro i i'; rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u' _ => ?_; ring
    simp only [hL]
    rw [sum_swap_fintype]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
    simp only [dotProduct, mulVec, map_sum, map_mul, Finset.mul_sum]
  unfold var_generator action_2
  cases b
  · by_cases h₀ : t = t₀
    · simp only [h₀, if_true, Bool.false_eq_true, if_false, aeval_C, algebraMap_eq]
      rw [Finset.sum_eq_single (e, e')]
      · simp
      · intro p _ hp; simp [hp]
      · simp
    · simp only [h₀, if_false, Bool.false_eq_true]
      exact product_upper_set _ _
  · by_cases h₀ : t = t₀
    · simp only [h₀, if_true]; exact lin _ _
    · by_cases h₁ : t = t₁
      · subst h₁; simp only [h₀, if_true, if_false]; exact lin _ _
      · simp only [h₀, h₁, if_false, if_true]; exact product_upper_set _ _

theorem homogeneous_poly_aeval (ε : extended_index_type_height_bound_main_4 g τ → κ) (e e' : E) :
    aeval (extended_substitution_polynomial H ε) (eval_2 H B t₀ t₁ e e') = kaehler_lift_from_P H B (indicator_map t₀ t₁ ε e e') := by
  classical
  unfold eval_2 indicator_map
  simp only [map_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
  rw [AlgHom.map_det]
  have hM : (aeval (extended_substitution_polynomial H ε)).mapMatrix (Matrix.of fun s t => var_generator H B t₀ t₁ j b e e' t s) =
      Matrix.of fun s t => ∑ p : E × E, action_2 t₀ t₁ (fun a e => (X (ε a, e) : MvPolynomial (κ × E) F))
        j b e e' t p * C (H p.1 ⬝ᵥ B s *ᵥ H p.2) := by
    refine Matrix.ext fun s t => ?_
    rw [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, gate_polynomial_aeval_identity]
  rw [hM]
  refine (det_of_matrix_product_decomposition (fun t p => action_2 t₀ t₁ (fun a e => (X (ε a, e) : MvPolynomial (κ × E) F))
    j b e e' t p) (fun s _ p => C (H p.1 ⬝ᵥ B s *ᵥ H p.2))).trans ?_
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_mul, map_prod]
  congr 1
  · refine Finset.prod_congr rfl fun t _ => ?_
    rw [gate_eval_commutes_with_ring_hom]
    simp [kaehler_lift_from_P]
  · have ratio_le_sum_cross : kaehler_lift_from_P (κ := κ) H B (X (Sum.inr q)) = C (height_correction_term_height_correction_bilinear_congruence B H q) := by simp [kaehler_lift_from_P]
    rw [ratio_le_sum_cross, height_correction_term_height_correction_bilinear_congruence, RingHom.map_det]
    rfl

theorem gate_polynomial_eval_expansion (p : extended_index_type_height_bound_main_4 g τ × Fin g → F) (j : Fin (g ^ 2)) (b : Bool) (e e' : E) (t s : τ) :
    eval p (var_generator H B t₀ t₁ j b e e' t s) =
      if b then
        (if t = t₀ then H e ⬝ᵥ B s *ᵥ (fun i => p ((j, true, t, true), i))
        else if t = t₁ then H e' ⬝ᵥ B s *ᵥ (fun i => p ((j, true, t, true), i))
        else (fun i => p ((j, true, t, false), i)) ⬝ᵥ B s *ᵥ (fun i => p ((j, true, t, true), i)))
      else
        (if t = t₀ then H e ⬝ᵥ B s *ᵥ H e'
        else (fun i => p ((j, false, t, false), i)) ⬝ᵥ B s *ᵥ (fun i => p ((j, false, t, true), i))) := by
  unfold var_generator
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs
  all_goals first
    | (simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]; done)
    | (rw [dotProduct_mulVec]; simp [dotProduct]; done)
    | simp

def degree_weight_determinant_span_membership (b : Bool) (t : τ) : ℕ :=
  if b then (if t = t₀ then 1 else if t = t₁ then 1 else 2) else (if t = t₀ then 0 else 2)

theorem gate_polynomial_is_homogeneous (j : Fin (g ^ 2)) (b : Bool) (e e' : E) (t s : τ) :
    (var_generator H B t₀ t₁ j b e e' t s).IsHomogeneous (degree_weight_determinant_span_membership t₀ t₁ b t) := by
  have lin : ∀ (a : extended_index_type_height_bound_main_4 g τ) (v : Fin g → F),
      (∑ i, C (v i) * X (a, i) : MvPolynomial (extended_index_type_height_bound_main_4 g τ × Fin g) F).IsHomogeneous 1 :=
    fun a v => IsHomogeneous.sum _ _ _ fun i _ => by simpa using (isHomogeneous_C _ (v i)).mul (isHomogeneous_X F (a, i))
  have product_upper_set : ∀ (a a' : extended_index_type_height_bound_main_4 g τ), (∑ i, ∑ i', X (a, i) * C (B s i i') * X (a', i') :
      MvPolynomial (extended_index_type_height_bound_main_4 g τ × Fin g) F).IsHomogeneous 2 :=
    fun a a' => IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.sum _ _ _ fun i' _ => by
      simpa using ((isHomogeneous_X F (a, i)).mul (isHomogeneous_C _ (B s i i'))).mul (isHomogeneous_X F (a', i'))
  unfold var_generator degree_weight_determinant_span_membership
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs
  all_goals first | exact isHomogeneous_C _ _ | exact lin _ _ | exact product_upper_set _ _

theorem total_degree_weight_sum {b : Bool} (hb : b ∈ bool_filter_set t₀ t₁) :
    ∑ t, degree_weight_determinant_span_membership t₀ t₁ b t = 2 * Fintype.card τ - 2 := by
  classical
  have hn : 1 ≤ Fintype.card τ := Fintype.card_pos_iff.mpr ⟨t₀⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t₀)]
  have hc : ((Finset.univ : Finset τ).erase t₀).card = Fintype.card τ - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  cases b
  · rw [Finset.sum_congr rfl fun t ht => show degree_weight_determinant_span_membership t₀ t₁ false t = 2 by
      simp [degree_weight_determinant_span_membership, Finset.ne_of_mem_erase ht]]
    simp only [Finset.sum_const, hc, smul_eq_mul, degree_weight_determinant_span_membership]
    simp; omega
  · have h₁₀ : t₁ ≠ t₀ := by intro h; simp [bool_filter_set, h] at hb
    have hm : t₁ ∈ (Finset.univ : Finset τ).erase t₀ := Finset.mem_erase.mpr ⟨h₁₀, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hm]
    rw [Finset.sum_congr rfl fun t ht => show degree_weight_determinant_span_membership t₀ t₁ true t = 2 by
      have := Finset.ne_of_mem_erase ht; have := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)
      simp [degree_weight_determinant_span_membership, *]]
    have hn2 : 2 ≤ Fintype.card τ := by
      have := Finset.card_le_univ ({t₀, t₁} : Finset τ)
      rw [Finset.card_pair (Ne.symm h₁₀)] at this; exact this
    rw [Finset.sum_const, Finset.card_erase_of_mem hm, hc, smul_eq_mul]
    simp [degree_weight_determinant_span_membership, h₁₀];      omega

theorem pairing_is_homogeneous (e e' : E) : (eval_2 H B t₀ t₁ e e').IsHomogeneous (2 * Fintype.card τ - 2) :=
  IsHomogeneous.sum _ _ _ fun j _ => IsHomogeneous.sum _ _ _ fun b hb => by
    rw [← total_degree_weight_sum t₀ t₁ hb]
    exact det_homogeneous_from_entries _ _ fun s t => gate_polynomial_is_homogeneous H B t₀ t₁ j b e e' t s

theorem pairing_sum_alg_equiv_degree_one (ε : extended_index_type_height_bound_main_4 g τ → κ) (e e' : E) :
    homogeneous_coefficients_lemmas 1 (sumAlgEquiv ℤ (κ × E) (τ → E × E) (indicator_map t₀ t₁ ε e e')) := by
  classical
  unfold indicator_map
  simp only [map_sum, map_mul, map_prod, gate_eval_commutes_with_ring_hom, sumAlgEquiv_X_inr, sumAlgEquiv_X_inl]
  refine homogeneous_coefficients_lemmas.G_sum _ _ fun j _ => homogeneous_coefficients_lemmas.G_sum _ _ fun b _ =>
    homogeneous_coefficients_lemmas.G_sum _ _ fun q _ => ?_
  have hw : ∀ t, homogeneous_coefficients_lemmas 0 (action_2 t₀ t₁ (fun a e => (X (ε a, e) :
      MvPolynomial (κ × E) (MvPolynomial (τ → E × E) ℤ))) j b e e' t (q t)) := by
    intro t; unfold action_2
    split_ifs
    all_goals first
      | exact homogeneous_coefficients_lemmas.one_2
      | exact homogeneous_coefficients_lemmas.zero_2 0
      | exact homogeneous_coefficients_lemmas.X _
      | simpa using (homogeneous_coefficients_lemmas.X _).mul (homogeneous_coefficients_lemmas.X _)
  have := (homogeneous_coefficients_lemmas.prod_2 Finset.univ (fun _ => 0) _ fun t _ => hw t).mul
    (homogeneous_coefficients_lemmas.C (σ := κ × E) (isHomogeneous_X ℤ q))
  simpa using this

theorem pairing_expand_right {k : ℕ} (I₀ : Fin k → E) (c : E → Fin k → F)
    (complex_sign_to_zmod2 : ∀ e s a, H e ⬝ᵥ B s *ᵥ H a = ∑ i, c e i * (H (I₀ i) ⬝ᵥ B s *ᵥ H a))
    (discrete_gaussian_lattice : ∀ e s, H e ᵥ* B s = ∑ i, c e i • (H (I₀ i) ᵥ* B s)) (e e' : E) :
    eval_2 H B t₀ t₁ e e' = ∑ i, C (c e i) * eval_2 H B t₀ t₁ (I₀ i) e' := by
  unfold eval_2
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine det_column_expansion t₀ _ (fun i => Matrix.of fun s t => var_generator H B t₀ t₁ j b (I₀ i) e' t s) _
    (fun i s t ht => by simp [var_generator, ht]) (fun s => ?_)
  cases b
  · simp [var_generator, complex_sign_to_zmod2 e s e', map_sum]
  · simp only [var_generator, Matrix.of_apply, if_true, discrete_gaussian_lattice e s, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

theorem pairing_expand_left {k : ℕ} (I₀ : Fin k → E) (c : E → Fin k → F)
    (complex_sign_to_zmod2 : ∀ e s a, H a ⬝ᵥ B s *ᵥ H e = ∑ i, c e i * (H a ⬝ᵥ B s *ᵥ H (I₀ i)))
    (discrete_gaussian_lattice : ∀ e s, H e ᵥ* B s = ∑ i, c e i • (H (I₀ i) ᵥ* B s)) (e e' : E) :
    eval_2 H B t₀ t₁ e e' = ∑ i, C (c e' i) * eval_2 H B t₀ t₁ e (I₀ i) := by
  unfold eval_2
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  cases b
  · refine det_column_expansion t₀ _ (fun i => Matrix.of fun s t => var_generator H B t₀ t₁ j false e (I₀ i) t s) _
      (fun i s t ht => by simp [var_generator, ht]) (fun s => ?_)
    simp [var_generator, complex_sign_to_zmod2 e' s e, map_sum]
  · have h₁₀ : t₁ ≠ t₀ := by intro h; simp [bool_filter_set, h] at hb
    refine det_column_expansion            t₁ _ (fun i => Matrix.of fun s t => var_generator H B t₀ t₁ j true e (I₀ i) t s) _
      (fun i s t ht => by simp [var_generator, ht]) (fun s => ?_)
    simp only [var_generator, Matrix.of_apply, if_true, h₁₀, if_false, discrete_gaussian_lattice e' s, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.determinant_span_membership
