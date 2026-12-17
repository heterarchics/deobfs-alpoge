module
public import Proofs.ramification_kahler_derivations

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open Finset

namespace derivation_matrix_constructions

def derivation_of_leibniz_rule {A : Type} [CommRing A] [Algebra ℚ A] (f : A → A) (bound_add_diophantine_approximation_bounds_7 : ∀ a b, f (a + b) = f a + f b)
    (hmul : ∀ a b, f (a * b) = a * f b + b * f a) : Derivation ℚ A A where
  toFun := f
  map_add' := bound_add_diophantine_approximation_bounds_7
  map_smul' q a := by simpa using map_rat_smul (AddMonoidHom.mk' f bound_add_diophantine_approximation_bounds_7) q a
  map_one_eq_zero' := by
    have h := hmul 1 1
    simp only [mul_one] at h
    linear_combination -h
  leibniz' a b := by simp [hmul, smul_eq_mul]

def mv_polynomial_map_coeff_derivation_matrix_constructions {M E E' : Type} [CommRing E] [CommRing E'] (f : E → E') (q : MvPolynomial M E) : MvPolynomial M E' :=
  ∑ β ∈ q.support, MvPolynomial.monomial β (f (q.coeff β))

lemma mv_polynomial_map_coeff_lemma {M E E' : Type} [CommRing E] [CommRing E'] (f : E → E') (h : f 0 = 0) (q : MvPolynomial M E)
    (β : M →₀ ℕ) : (mv_polynomial_map_coeff_derivation_matrix_constructions f q).coeff β = f (q.coeff β) := by
  classical
  rw [mv_polynomial_map_coeff_derivation_matrix_constructions, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
  split_ifs with hβ
  · rfl
  · rw [not_not.mp hβ, h]

lemma map_monomial_2 {M E E' : Type} [CommRing E] [CommRing E'] (f : E → E') (h : f 0 = 0) (β : M →₀ ℕ) (c : E) :
    mv_polynomial_map_coeff_derivation_matrix_constructions f (MvPolynomial.monomial β c) = MvPolynomial.monomial β (f c) := by
  classical
  ext β'
  rw [mv_polynomial_map_coeff_lemma f h, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  split_ifs
  · rfl
  · exact h

lemma map_map_comp_derivation_matrix_constructions {M E E' E'' : Type} [CommRing E] [CommRing E'] [CommRing E''] (f : E → E') (h : f 0 = 0)
    (g : E' → E'') (h' : g 0 = 0) (q : MvPolynomial M E) : mv_polynomial_map_coeff_derivation_matrix_constructions g (mv_polynomial_map_coeff_derivation_matrix_constructions f q) = mv_polynomial_map_coeff_derivation_matrix_constructions (g ∘ f) q := by
  ext β
  rw [mv_polynomial_map_coeff_lemma g h', mv_polynomial_map_coeff_lemma f h, mv_polynomial_map_coeff_lemma (g ∘ f) (by simp [h, h'])]
  rfl

lemma derivation_euler_formula {E M : Type} [CommRing E] [Fintype M] (D : M → E → E) (q : MvPolynomial M E) :
    derivation_lift_to_mv_polynomial D q = ∑ i, MvPolynomial.X i * mv_polynomial_map_coeff_derivation_matrix_constructions (D i) q :=
  rfl

section Step
variable {E M : Type} [CommRing E] [Algebra ℚ E] [Fintype M] (D : M → Derivation ℚ E E)
  (δ : Derivation ℚ (MvPolynomial M E) (MvPolynomial M E)) (hδ : ∀ q, δ q = derivation_lift_to_mv_polynomial (fun i => D i) q)
include hδ

lemma derivation_constant_derivation_matrix_constructions (c : E) : δ (MvPolynomial.C c) = ∑ i, MvPolynomial.X i * MvPolynomial.C (D i c) := by
  rw [hδ, derivation_euler_formula]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← MvPolynomial.monomial_zero', map_monomial_2 _ (map_zero (D i)), MvPolynomial.monomial_zero']

lemma derivation_variable_zero (j : M) : δ (MvPolynomial.X j) = 0 := by
  rw [hδ, derivation_euler_formula]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h0 : mv_polynomial_map_coeff_derivation_matrix_constructions (D i) (MvPolynomial.X j : MvPolynomial M E) = 0 := by
    rw [show (MvPolynomial.X j : MvPolynomial M E) = MvPolynomial.monomial (Finsupp.single j 1) 1 from rfl,
      map_monomial_2 _ (map_zero (D i)), Derivation.map_one_eq_zero, MvPolynomial.monomial_zero]
  rw [h0, mul_zero]

end Step

section Mat
variable {O R₀ ι M : Type} [CommRing O] [CommRing R₀] [Fintype ι] [DecidableEq ι]

def matrix_val_extension (φ : O →+* Matrix ι ι R₀) : MvPolynomial M O →+* Matrix ι ι (MvPolynomial M R₀) :=
  AddMonoidAlgebra.liftNCRingHom ((MvPolynomial.C : R₀ →+* MvPolynomial M R₀).mapMatrix.comp φ)
    ((Matrix.scalar ι : MvPolynomial M R₀ →+* _).toMonoidHom.comp (MvPolynomial.monomialOneHom R₀ M))
    (fun _ _ => (Matrix.scalar_commute _ (fun r => Commute.all _ r) _).symm)

lemma matrix_val_entry_eq_map (φ : O →+* Matrix ι ι R₀) (q : MvPolynomial M O) (a b : ι) :
    matrix_val_extension φ q a b = mv_polynomial_map_coeff_derivation_matrix_constructions (fun o => φ o a b) q := by
  induction q using MvPolynomial.induction_on' with
  | monomial u o =>
    rw [map_monomial_2 _ (by simp), ← MvPolynomial.single_eq_monomial]
    simp [matrix_val_extension, Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
    rw [show MvPolynomial.monomialOneHom R₀ M (Multiplicative.ofAdd u) = MvPolynomial.monomial u 1 from rfl,
      MvPolynomial.C_mul_monomial, mul_one]
  | add p q hp hq =>
    rw [map_add, Matrix.add_apply, hp, hq]
    have hz : (fun o : O => φ o a b) 0 = 0 := by simp
    ext β
    simp [mv_polynomial_map_coeff_lemma (fun o : O => φ o a b) hz]

lemma matrix_val_mul_X (φ : O →+* Matrix ι ι R₀) (i : M) (q : MvPolynomial M O) (a b : ι) :
    matrix_val_extension φ (MvPolynomial.X i * q) a b = MvPolynomial.X i * matrix_val_extension φ q a b := by
  have hX : matrix_val_extension φ (MvPolynomial.X i) = Matrix.scalar ι (MvPolynomial.X i) := by
    rw [show (MvPolynomial.X i : MvPolynomial M O) = MvPolynomial.monomial (Finsupp.single i 1) 1 from rfl,
      ← MvPolynomial.single_eq_monomial]
    simp only [matrix_val_extension, AddMonoidAlgebra.liftNCRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    simp
    rw [Matrix.map_one _ (map_zero _) (map_one _), one_mul]
    rfl
  rw [map_mul, hX, Matrix.scalar_apply, Matrix.diagonal_mul]

lemma matrix_val_C (φ : O →+* Matrix ι ι R₀) (o : O) (a b : ι) :
    matrix_val_extension (M := M) φ (MvPolynomial.C o) a b = MvPolynomial.C (φ o a b) := by
  rw [matrix_val_entry_eq_map, ← MvPolynomial.monomial_zero', map_monomial_2 _ (by simp), MvPolynomial.monomial_zero']

lemma det_congruent_mod_ideal {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] (I : Ideal R) (A B : Matrix n n R)
    (h : ∀ a b, A a b - B a b ∈ I) : A.det - B.det ∈ I := by
  rw [← Ideal.Quotient.eq, RingHom.map_det, RingHom.map_det]
  congr 1
  ext a b
  exact Ideal.Quotient.eq.mpr (h a b)

end Mat

section setup_data
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : witt_polynomial_data k K} {ι M : Type} [DecidableEq ι]
  {P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι)} (Y : ramification_data_heights_valuations_kahler P) {e : ℕ} (Φ : matrix_filtration_data Y e) (p : M → ι)

def p_derivation (i : M) : Derivation ℚ P.L P.L :=
  derivation_of_leibniz_rule (fun c => ∑ j, transition_coefficient_heights_valuations_kahler P (p i) j • P.pd (.inl j) c)
    (fun a b => by simp [Finset.sum_add_distrib, mul_add])
    (fun a b => by
      simp only [Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring)

lemma p_derivation_apply (i : M) (c : P.L) : p_derivation p i c = ∑ j, transition_coefficient_heights_valuations_kahler P (p i) j • P.pd (.inl j) c := rfl

def y_derivation (i : M) : Derivation ℚ Y.E Y.E :=
  derivation_of_leibniz_rule (fun g => ∑ j, transition_coefficient_heights_valuations_kahler P (p i) j • Y.pd (.inl j) g)
    (fun a b => by simp [Finset.sum_add_distrib, smul_add])
    (fun a b => by
      simp only [Derivation.leibniz, smul_eq_mul, smul_add, mul_smul_comm, Finset.sum_add_distrib,
        Finset.mul_sum])

lemma y_derivation_apply (i : M) (g : Y.E) : y_derivation Y p i g = ∑ j, transition_coefficient_heights_valuations_kahler P (p i) j • Y.pd (.inl j) g := rfl

lemma y_derivation_preserves_ideal (i : M) (g : Y.E) (hg : g ∈ Φ.O) : y_derivation Y p i g ∈ Φ.O :=
  Φ.O.sum_mem fun _ _ => Φ.O.smul_mem (Φ.upper_range_set_is_closed _ g hg) _

def phi_derivation (i : M) : Derivation ℚ Φ.O Φ.O :=
  derivation_of_leibniz_rule (fun g => ⟨y_derivation Y p i g, y_derivation_preserves_ideal Y Φ p i g g.2⟩)
    (fun a b => Subtype.ext (map_add (y_derivation Y p i) (a : Y.E) b))
    (fun a b => Subtype.ext (by simp))

lemma mat_eq_explicit_formula (i : M) (g : Φ.O) : (phi_derivation Y Φ p i g : Y.E) = y_derivation Y p i g := rfl

def derivation_from_basis_element (a : 𝓑.witt_polynomial_data_index_type) : Derivation ℚ P.L P.L :=
  derivation_of_leibniz_rule (derived_automorphism P a) (map_add _) (fun a b => by simp [Derivation.leibniz, smul_eq_mul])

lemma mat_commutes_with (i : M) (g : Φ.O) (a b : Fin (𝓑.m + 1)) : Φ.mat (phi_derivation Y Φ p i g) a b = p_derivation p i (Φ.mat g a b) := by
  have h : phi_derivation Y Φ p i g = ∑ j, transition_coefficient_heights_valuations_kahler P (p i) j • (⟨_, Φ.upper_range_set_is_closed (.inl j) g g.2⟩ : Φ.O) := by
    apply Subtype.ext
    simp [mat_eq_explicit_formula, y_derivation_apply]
  rw [h, map_sum, p_derivation_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Matrix.smul_apply, Φ.mat_map_eq, Matrix.map_apply, smul_eq_mul]

end setup_data

section Points
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : witt_polynomial_data k K} {ι : Type} [DecidableEq ι]
  {P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι)} (Y : ramification_data_heights_valuations_kahler P) {e : ℕ} (Φ : matrix_filtration_data Y e)

lemma e_minus_x_ne_zero (q : 𝓑.witt_polynomial_data_index_type ⊕ ι) : ((e : P.L) - P.x q 𝓑.t) ≠ 0 := by
  intro h
  have h1 : P.x q 𝓑.t = P.x q (e : K) := by
    rw [map_natCast]
    linear_combination -h
  have h2 : 𝓑.t = (e : K) := (P.x q).toRingHom.injective h1
  apply 𝓑.transcendental
  rw [h2, ← map_natCast (algebraMap k K) e]
  exact isAlgebraic_algebraMap _

lemma pd_inl_x_inr_zero (j : 𝓑.witt_polynomial_data_index_type) (q : ι) (f : K) : P.pd (.inl j) (P.x (.inr q) f) = 0 := by
  rw [P.pd_diagonal]
  simp

lemma pd_inl_of_e_formula (j : 𝓑.witt_polynomial_data_index_type) :
    P.pd (.inl j) (characteristic_polynomial_value P e) = -(((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹ * characteristic_polynomial_value P e) := by
  have hN : characteristic_polynomial_value P e = ((e : P.L) - P.x (.inl j) 𝓑.t) * ∏ l ∈ univ.erase j, ((e : P.L) - P.x (.inl l) 𝓑.t) :=
    (Finset.mul_prod_erase _ _ (mem_univ j)).symm
  have h_prod_bound : P.pd (.inl j) (∏ l ∈ univ.erase j, ((e : P.L) - P.x (.inl l) 𝓑.t)) = 0 := by
    apply Finset.prod_induction _ (fun x => P.pd (.inl j) x = 0)
    · intro a b ha hb
      rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
    · exact Derivation.map_one_eq_zero _
    · intro l hl
      rw [map_sub, Derivation.map_natCast, P.pd_diagonal]
      simp [Ne.symm (Finset.ne_of_mem_erase hl)]
  have hj : P.pd (.inl j) ((e : P.L) - P.x (.inl j) 𝓑.t) = -1 := by
    rw [map_sub, Derivation.map_natCast, P.pd_diagonal]
    simp [𝓑.det_t_eq_one]
  rw [hN, Derivation.leibniz, h_prod_bound, hj, smul_zero, zero_add, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (e_minus_x_ne_zero (e := e) (.inl j)), one_mul, mul_neg_one]

lemma as_matrix_sum (a : 𝓑.witt_polynomial_data_index_type) (c : P.L) :
    derived_automorphism P a c = ∑ j, (Matrix.of fun j b => one_point_coords P (.inl j) b)⁻¹ a j * P.pd (.inl j) c := by
  simp [derived_automorphism]

lemma on_x_inl (a : 𝓑.witt_polynomial_data_index_type) (j : 𝓑.witt_polynomial_data_index_type) :
    derived_automorphism P a (P.x (.inl j) 𝓑.t) = (Matrix.of fun j b => one_point_coords P (.inl j) b)⁻¹ a j := by
  rw [as_matrix_sum]
  simp [P.pd_diagonal, 𝓑.det_t_eq_one]

lemma in_O (q : ι) (n : ℕ) : Y.derivative_element q n ∈ Φ.O := by
  have h0 : Y.kernel (.inr q) - ∑ j, transition_coefficient_heights_valuations_kahler P q j • Y.kernel (.inl j) ∈ Φ.O :=
    Φ.O.sub_mem (Φ.kernel_in_filtration _) (Φ.O.sum_mem fun _ _ => Φ.O.smul_mem (Φ.kernel_in_filtration _) _)
  have is_match_at : ∀ m, (Y.pd (.inr q))^[m] (Y.kernel (.inr q) - ∑ j, transition_coefficient_heights_valuations_kahler P q j • Y.kernel (.inl j)) ∈ Φ.O := by
    intro m
    induction m with
    | zero => exact h0
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact Φ.upper_range_set_is_closed _ _ ih
  rw [ramification_data_heights_valuations_kahler.derivative_element, Rat.smul_def, ← map_ratCast (algebraMap P.L Y.E)]
  exact Φ.O.mul_mem (Φ.O.algebraMap_mem _) (is_match_at n)

lemma trace_formula_derivation_matrix_constructions (q : ι) : (Φ.mat ⟨Y.derivative_element q 0, in_O Y Φ q 0⟩).trace =
    ((e : P.L) - P.x (.inr q) 𝓑.t)⁻¹ - ∑ j, transition_coefficient_heights_valuations_kahler P q j * ((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹ := by
  have h : (⟨Y.derivative_element q 0, in_O Y Φ q 0⟩ : Φ.O) =
      ⟨_, Φ.kernel_in_filtration (.inr q)⟩ - ∑ j, transition_coefficient_heights_valuations_kahler P q j • (⟨_, Φ.kernel_in_filtration (.inl j)⟩ : Φ.O) := by
    apply Subtype.ext
    simp [ramification_data_heights_valuations_kahler.derivative_element]
  rw [h, map_sub, map_sum, Matrix.trace_sub, Matrix.trace_sum, Φ.trace_eq_inv]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Matrix.trace_smul, Φ.trace_eq_inv, smul_eq_mul]

end Points

section derivation_extension_lattice_reduction
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : witt_polynomial_data k K} {ι M : Type} [DecidableEq ι]
  {P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι)} (p : M → ι)

lemma x_inr_zero (i : M) (q : ι) (f : K) : p_derivation p i (P.x (.inr q) f) = 0 := by
  simp [p_derivation_apply, pd_inl_x_inr_zero]

lemma inverse_inr_zero (i : M) (e : ℕ) (q : ι) : p_derivation p i ((e : P.L) - P.x (.inr q) 𝓑.t)⁻¹ = 0 := by
  rw [p_derivation_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Derivation.leibniz_inv, map_sub, Derivation.map_natCast, pd_inl_x_inr_zero]
  simp

lemma expansion_derivation_matrix_constructions (i : M) (c : P.L) : p_derivation p i c = ∑ a, one_point_coords P (.inr (p i)) a * derived_automorphism P a c := by
  simp only [p_derivation_apply, transition_coefficient_heights_valuations_kahler, on_x_inl]
  simp only [as_matrix_sum, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end derivation_extension_lattice_reduction

section Main
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : witt_polynomial_data k K} {ι M : Type} [DecidableEq ι] [Fintype M]
  {P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι)} (Y : ramification_data_heights_valuations_kahler P) {e : ℕ} (Φ : matrix_filtration_data Y e) (p : M → ι)

lemma derivation_compatibility_derivation_matrix_constructions (adjoin_map_2 : Derivation ℚ (MvPolynomial M P.L) (MvPolynomial M P.L))
    (h_lower_bound_2 : ∀ q, adjoin_map_2 q = derivation_lift_to_mv_polynomial (fun i => ⇑(p_derivation p i)) q)
    (h_main_result_4 : Derivation ℚ (MvPolynomial 𝓑.witt_polynomial_data_index_type P.L) (MvPolynomial 𝓑.witt_polynomial_data_index_type P.L))
    (h_det_eq_6 : ∀ q, h_main_result_4 q = derivation_lift_to_mv_polynomial (fun a => ⇑(derivation_from_basis_element (P := P) a)) q) (q : MvPolynomial 𝓑.witt_polynomial_data_index_type P.L) :
    edge_point (fun i => one_point_coords P (.inr (p i))) (mv_polynomial_derivation_lift P q) = adjoin_map_2 (edge_point (fun i => one_point_coords P (.inr (p i))) q) := by
  have hF : ∀ q, mv_polynomial_derivation_lift P q = h_main_result_4 q := fun q => (h_det_eq_6 q).symm
  have h_n_plus_one_x_lt_one : ∀ a, adjoin_map_2 (edge_point (fun i => one_point_coords P (.inr (p i))) (MvPolynomial.X a)) = 0 := by
    intro a
    rw [edge_point, MvPolynomial.aeval_X, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Derivation.leibniz, derivation_variable_zero _ adjoin_map_2 h_lower_bound_2, derivation_constant_derivation_matrix_constructions _ adjoin_map_2 h_lower_bound_2]
    simp [one_point_coords, x_inr_zero]
  induction q using MvPolynomial.induction_on
  next c =>
    rw [hF, derivation_constant_derivation_matrix_constructions _ h_main_result_4 h_det_eq_6, edge_point, edge_point, map_sum, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      derivation_constant_derivation_matrix_constructions _ adjoin_map_2 h_lower_bound_2]
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, expansion_derivation_matrix_constructions,
      Finset.sum_mul, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      rw [show ∀ b c, derivation_from_basis_element (P := P) b c = derived_automorphism P b c from fun _ _ => rfl]
      ring
  next f g hf hg =>
    rw [hF, map_add, ← hF, ← hF]
    simp only [edge_point, map_add] at hf hg ⊢
    rw [hf, hg]
  next f a hf =>
    rw [hF, Derivation.leibniz, derivation_variable_zero _ h_main_result_4 h_det_eq_6, smul_zero, zero_add, smul_eq_mul, ← hF]
    have h := h_n_plus_one_x_lt_one a
    simp only [edge_point, map_mul] at hf h ⊢
    rw [hf, Derivation.leibniz, h, smul_zero, zero_add, smul_eq_mul]

lemma mat_trace_derivations_commute (derivation_arg : Derivation ℚ (MvPolynomial M Φ.O) (MvPolynomial M Φ.O))
    (h_open_set_2 : ∀ q, derivation_arg q = derivation_lift_to_mv_polynomial (fun i => ⇑(phi_derivation Y Φ p i)) q)
    (adjoin_map_2 : Derivation ℚ (MvPolynomial M P.L) (MvPolynomial M P.L))
    (h_lower_bound_2 : ∀ q, adjoin_map_2 q = derivation_lift_to_mv_polynomial (fun i => ⇑(p_derivation p i)) q) (g : MvPolynomial M Φ.O) :
    matrix_val_extension Φ.mat.toRingHom (derivation_arg g) = (matrix_val_extension Φ.mat.toRingHom g).map adjoin_map_2 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.map_apply, h_open_set_2, h_lower_bound_2, derivation_euler_formula, derivation_euler_formula, map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [matrix_val_mul_X, matrix_val_entry_eq_map, matrix_val_entry_eq_map, map_map_comp_derivation_matrix_constructions (⇑(phi_derivation Y Φ p i)) (map_zero _) _ (by simp),
    map_map_comp_derivation_matrix_constructions _ (by simp) (⇑(p_derivation p i)) (map_zero _)]
  congr 2
  funext o
  exact mat_commutes_with Y Φ p i o a b

lemma trace_of_sum_X_times_matrix :
    (matrix_val_extension Φ.mat.toRingHom (∑ i, MvPolynomial.X i * MvPolynomial.C
      (⟨Y.derivative_element (p i) 0, in_O Y Φ (p i) 0⟩ : Φ.O))).trace =
    (∑ i, MvPolynomial.C ((e : P.L) - P.x (.inr (p i)) 𝓑.t)⁻¹ * MvPolynomial.X i) +
      ∑ i, MvPolynomial.X i * MvPolynomial.C (-∑ j, transition_coefficient_heights_valuations_kahler P (p i) j * ((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹) := by
  rw [map_sum, Matrix.trace_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (matrix_val_extension Φ.mat.toRingHom (MvPolynomial.X i * MvPolynomial.C
      (⟨Y.derivative_element (p i) 0, in_O Y Φ (p i) 0⟩ : Φ.O))).trace =
      MvPolynomial.X i * MvPolynomial.C (Φ.mat ⟨Y.derivative_element (p i) 0, in_O Y Φ (p i) 0⟩).trace := by
    simp only [Matrix.trace, Matrix.diag, matrix_val_mul_X, matrix_val_C, ← Finset.mul_sum, map_sum]
    rfl
  rw [h, trace_formula_derivation_matrix_constructions, sub_eq_add_neg, map_add]
  ring

end Main

section Trunc
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : witt_polynomial_data k K} {ι M : Type} [DecidableEq ι] [Fintype M]
  {P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι)} (Y : ramification_data_heights_valuations_kahler P) {e : ℕ} (Φ : matrix_filtration_data Y e) (p : M → ι)

lemma matrix_entry_divisibility_derivation_matrix_constructions (κ : PowerSeries (MvPolynomial M P.L)) (γ : M → ℕ → PowerSeries (MvPolynomial M P.L))
    (exp_nilpotent_intertiner : Y.power_series_converges_to_power_series_convergence p κ γ) (T : PowerSeries (MvPolynomial M Φ.O))
    (hB : ∀ m β, ((PowerSeries.coeff m T).coeff β : Y.E) = (PowerSeries.coeff m (Y.ramification_power_series p)).coeff β)
    (n : ℕ) (a b : Fin (𝓑.m + 1)) :
    PowerSeries.X ^ n ∣ (κ • (1 : Matrix _ _ _) + ∑ l, ∑ j ∈ range n, γ l j •
      (Φ.matrix_of_element (Y.derivative_element (p l) j)).map fun a => PowerSeries.C (MvPolynomial.C a) :
        Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) (PowerSeries (MvPolynomial M P.L))) a b -
      PowerSeries.mk (fun m => matrix_val_extension Φ.mat.toRingHom (PowerSeries.coeff m T) a b) := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro m hm
  rw [map_sub, PowerSeries.coeff_mk, sub_eq_zero]
  ext β
  rw [matrix_val_entry_eq_map, mv_polynomial_map_coeff_lemma _ (by simp)]
  have hu : (PowerSeries.coeff m T).coeff β = algebraMap P.L Φ.O ((PowerSeries.coeff m κ).coeff β) +
      ∑ l, ∑ j ∈ range m, (PowerSeries.coeff m (γ l j)).coeff β •
        (⟨Y.derivative_element (p l) j, in_O Y Φ (p l) j⟩ : Φ.O) := by
    apply Subtype.ext
    rw [hB, exp_nilpotent_intertiner.2]
    simp
  have h_matrix_def_2 : ∀ l j, Φ.matrix_of_element (Y.derivative_element (p l) j) = Φ.mat ⟨_, in_O Y Φ (p l) j⟩ := fun l j => by
    unfold matrix_filtration_data.matrix_of_element
    simp [in_O Y Φ (p l) j]
  have h_witness_34 : ∀ (q : MvPolynomial M P.L) (x : P.L) β, (q * MvPolynomial.C x).coeff β = q.coeff β * x :=
    fun q x β => by rw [mul_comm, MvPolynomial.coeff_C_mul, mul_comm]
  have hsum : ∀ F : M → ℕ → P.L, ∑ l, ∑ j ∈ range n, (PowerSeries.coeff m (γ l j)).coeff β * F l j =
      ∑ l, ∑ j ∈ range m, (PowerSeries.coeff m (γ l j)).coeff β * F l j := by
    intro F
    refine Finset.sum_congr rfl fun l _ => (Finset.sum_subset (Finset.range_mono hm.le) fun j _ hj => ?_).symm
    have hz := PowerSeries.X_pow_dvd_iff.mp (exp_nilpotent_intertiner.1 l j) m (by simp at hj; omega)
    simp [hz]
  rw [hu]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.map_apply, h_matrix_def_2, smul_eq_mul,
    map_add, map_sum, PowerSeries.coeff_mul_C,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, Matrix.algebraMap_matrix_apply, map_smul]
  by_cases hab : a = b
  · subst hab
    simp [hsum, h_witness_34]
  · simp [hab, hsum, h_witness_34]

end Trunc

end derivation_matrix_constructions

open derivation_matrix_constructions in
theorem main_theorem_22 : derivation_matrix_constructions := by
  intro h_const_apply hps k K _ _ _ _ 𝓑 ι M _ _ P Y e Φ p κ γ exp_nilpotent_intertiner n
  obtain ⟨derivation_arg, h_open_set_2⟩ := (hps Φ.O M (phi_derivation Y Φ p)).1
  obtain ⟨adjoin_map_2, h_lower_bound_2⟩ := (hps P.L M (p_derivation p)).1
  obtain ⟨h_main_result_4, h_det_eq_6⟩ := (hps P.L 𝓑.witt_polynomial_data_index_type (derivation_from_basis_element (P := P))).1
  set mv_poly_int_to_complex_reindex : MvPolynomial M Φ.O :=
    ∑ i, MvPolynomial.X i * MvPolynomial.C (⟨Y.derivative_element (p i) 0, in_O Y Φ (p i) 0⟩ : Φ.O) with valuation_lt_one_2
  have hB : ∀ m β, ((PowerSeries.coeff m (twisted_gl_map derivation_arg mv_poly_int_to_complex_reindex)).coeff β : Y.E) =
      (PowerSeries.coeff m (Y.ramification_power_series p)).coeff β := by
    intro m β
    have h1 : twisted_gl_map (⇑derivation_arg) mv_poly_int_to_complex_reindex = twisted_gl_map (derivation_lift_to_mv_polynomial fun i => ⇑(phi_derivation Y Φ p i)) mv_poly_int_to_complex_reindex := by
      congr 1
      funext q
      exact h_open_set_2 q
    have h2 : MvPolynomial.map Φ.O.val.toRingHom mv_poly_int_to_complex_reindex =
        ∑ i, MvPolynomial.X i * MvPolynomial.C (Y.derivative_element (p i) 0) := by
      simp [valuation_lt_one_2]
    have h3 := (hps Φ.O M (phi_derivation Y Φ p)).2 Y.E (y_derivation Y p) Φ.O.val.toRingHom (fun _ _ => rfl) mv_poly_int_to_complex_reindex m
    rw [h2] at h3
    have h4 := congrArg (fun q => q.coeff β) h3
    rw [MvPolynomial.coeff_map] at h4
    rw [h1]
    exact h4.symm
  obtain ⟨-, -, -, det_bound_divisibility⟩ := h_const_apply (MvPolynomial M Φ.O) derivation_arg
  have hA := det_bound_divisibility (MvPolynomial M P.L) (Fin (𝓑.m + 1)) adjoin_map_2 (matrix_val_extension Φ.mat.toRingHom)
    (mat_trace_derivations_commute Y Φ p derivation_arg h_open_set_2 adjoin_map_2 h_lower_bound_2) mv_poly_int_to_complex_reindex
  obtain ⟨log_sum_eq, h_exp_eq_abs_norm, polynomial_property, -⟩ := h_const_apply (MvPolynomial M P.L) adjoin_map_2
  rw [trace_of_sum_X_times_matrix, log_sum_eq, h_exp_eq_abs_norm] at hA
  · have boolean_component_weight : adjoin_map_2 (MvPolynomial.C (characteristic_polynomial_value P e)) = (∑ i, MvPolynomial.X i *
        MvPolynomial.C (-∑ j, transition_coefficient_heights_valuations_kahler P (p i) j * ((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹)) * MvPolynomial.C (characteristic_polynomial_value P e) := by
      rw [derivation_constant_derivation_matrix_constructions _ adjoin_map_2 h_lower_bound_2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [p_derivation_apply, mul_assoc, ← map_mul]
      congr 2
      simp only [pd_inl_of_e_formula, smul_eq_mul, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ (c : P.L) (q : MvPolynomial 𝓑.witt_polynomial_data_index_type P.L),
        edge_point (fun i => one_point_coords P (.inr (p i))) (c • q) = c • edge_point (fun i => one_point_coords P (.inr (p i))) q :=
      fun c q => map_smul (MvPolynomial.aeval _) c q
    have hC : edge_point (fun i => one_point_coords P (.inr (p i))) (MvPolynomial.C (characteristic_polynomial_value P e)) = MvPolynomial.C (characteristic_polynomial_value P e) :=
      MvPolynomial.aeval_C _ _
    have is_match_at : ∀ r q, edge_point (fun i => one_point_coords P (.inr (p i))) ((mv_polynomial_derivation_lift P)^[r] q) =
        (⇑adjoin_map_2)^[r] (edge_point (fun i => one_point_coords P (.inr (p i))) q) := by
      intro r
      induction r with
      | zero => exact fun q => rfl
      | succ r ih =>
        intro q
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', derivation_compatibility_derivation_matrix_constructions p adjoin_map_2 h_lower_bound_2 h_main_result_4 h_det_eq_6, ih]
    have hT : PowerSeries.C (MvPolynomial.C (characteristic_polynomial_value P e)) * twisted_gl_map adjoin_map_2 (∑ i, MvPolynomial.X i *
        MvPolynomial.C (-∑ j, transition_coefficient_heights_valuations_kahler P (p i) j * ((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹)) =
        power_series_construction P p (characteristic_polynomial_value P e) := by
      ext m
      rw [PowerSeries.coeff_C_mul, polynomial_property _ _ m boolean_component_weight, power_series_construction, PowerSeries.coeff_mk, partial_derivative_coeff_test_matrix_bilinear_expansion, aeval_homogeneous_scaling_span_integrality_transcendence, is_match_at, hC,
        ← algebraMap_smul P.L ((m.factorial : ℚ)⁻¹)]
      congr 1
      simp
    have key : ∀ c D₁ D₂ E t : PowerSeries (MvPolynomial M P.L), PowerSeries.X ^ n ∣ D₁ - D₂ → D₂ = E * t →
        PowerSeries.X ^ n ∣ c * D₁ - E * (c * t) := by
      intro c D₁ D₂ E t h h2
      rw [show c * D₁ - E * (c * t) = c * (D₁ - D₂) by rw [h2]; ring]
      exact dvd_mul_of_dvd_right h _
    rw [← hT]
    refine key _ _ _ _ _ ?_ hA
    rw [← Ideal.mem_span_singleton]
    refine det_congruent_mod_ideal _ _ _ fun a b => Ideal.mem_span_singleton.mpr ?_
    rw [Matrix.of_apply]
    exact matrix_entry_divisibility_derivation_matrix_constructions Y Φ p κ γ exp_nilpotent_intertiner _ hB n a b
  · rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Derivation.leibniz, derivation_variable_zero _ adjoin_map_2 h_lower_bound_2, derivation_constant_derivation_matrix_constructions _ adjoin_map_2 h_lower_bound_2]
    simp [inverse_inr_zero]

end valuation_height_bounds_4.heights_valuations_kahler
