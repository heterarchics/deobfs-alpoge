import Proofs.field_parametrization
import Proofs.transcendence_conjectures

noncomputable section

namespace bounded_height_framework.quartic_invariant_dependence_conjectures

open NumberField IsDedekindDomain Height Module bounded_height_framework.valuation_dichotomy_main bounded_height_framework.valuation_dichotomy_main.Field bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_derivation_core

namespace quadratic_evaluation_linear_independence

theorem option_elim_to_sum {k : Type} [Field k] [CharZero k] (S : Set k) (hS : S.Countable) :
    Nonempty (Subfield.closure S →+* ℂ) := by
  set drop_first_var_aeval := Subfield.closure S
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℤ drop_first_var_aeval
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis ℤ ℂ
  have transition_matrix_existence : Cardinal.mk drop_first_var_aeval ≤ Cardinal.aleph0 :=
    (Subfield.cardinalMk_closure_le_max S).trans (max_le hS.le_aleph0 le_rfl)
  have hC : Cardinal.mk ℂ = Cardinal.mk t :=
    IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht (by simp)
      (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)
  have hst : Cardinal.mk s ≤ Cardinal.mk t := by
    rw [← hC, Cardinal.mk_complex]
    exact ((Cardinal.mk_set_le s).trans transition_matrix_existence).trans Cardinal.aleph0_lt_continuum.le
  obtain ⟨j⟩ := hst
  have hind : AlgebraicIndependent ℤ (fun x : s => (j x : ℂ)) := ht.1.comp _ j.injective
  let R := Algebra.adjoin ℤ (Set.range (Subtype.val : s → drop_first_var_aeval))
  let g : R →+* ℂ := ((MvPolynomial.aeval fun x : s => (j x : ℂ)).comp
    hs.1.aevalEquiv.symm.toAlgHom).toRingHom
  have hg : Function.Injective g :=
    Function.Injective.comp (f := hs.1.aevalEquiv.symm) hind hs.1.aevalEquiv.symm.injective
  let _ : Algebra R ℂ := g.toAlgebra
  have : Module.IsTorsionFree R ℂ := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun r m h => ?_
    rw [Algebra.smul_def, mul_eq_zero] at h
    rcases h with h | h
    · exact Or.inl (hg (by rw [map_zero]; exact h))
    · exact Or.inr h
  have : Module.IsTorsionFree R drop_first_var_aeval := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun r m h => ?_
    rw [Algebra.smul_def, mul_eq_zero] at h
    rcases h with h | h
    · exact Or.inl (Subtype.ext (by simpa using h))
    · exact Or.inr h
  have : Algebra.IsAlgebraic R drop_first_var_aeval := hs.isAlgebraic
  exact ⟨(IsAlgClosed.lift (R := R) (S := drop_first_var_aeval) (M := ℂ)).toRingHom⟩

open Polynomial IntermediateField

def ev {drop_first_var_aeval K : Type} [Field drop_first_var_aeval] [Field K] (σ : drop_first_var_aeval →+* K) (t y : K) : drop_first_var_aeval[X][X] →+* K :=
  eval₂RingHom (eval₂RingHom σ t) y

def valuation_structure_valuation_core_properties {drop_first_var_aeval K : Type} [Field drop_first_var_aeval] [Field K] (σ : drop_first_var_aeval →+* K) (t y : K) (pair_zero_eq_encode_decode_state : drop_first_var_aeval[X]) : Prop :=
  y ^ 2 = pair_zero_eq_encode_decode_state.eval₂ σ t ∧ ∀ A B : drop_first_var_aeval[X], A.eval₂ σ t + B.eval₂ σ t * y = 0 → A = 0 ∧ B = 0

theorem mod_quadratic_degree_bound {drop_first_var_aeval : Type} [Field drop_first_var_aeval] (pair_zero_eq_encode_decode_state : drop_first_var_aeval[X]) (G : drop_first_var_aeval[X][X]) :
    (G %ₘ (X ^ 2 - C pair_zero_eq_encode_decode_state)).natDegree ≤ 1 := by
  have hm : (X ^ 2 - C pair_zero_eq_encode_decode_state : drop_first_var_aeval[X][X]).Monic := monic_X_pow_sub_C _ two_ne_zero
  have h1 : (X ^ 2 - C pair_zero_eq_encode_decode_state : drop_first_var_aeval[X][X]) ≠ 1 := by
    intro h
    have := congrArg natDegree h
    rw [natDegree_X_pow_sub_C, natDegree_one] at this
    exact two_ne_zero this
  have := natDegree_modByMonic_lt G hm h1
  rw [natDegree_X_pow_sub_C] at this
  omega

theorem ev_mod_elliptic_curve {drop_first_var_aeval K : Type} [Field drop_first_var_aeval] [Field K] {σ : drop_first_var_aeval →+* K} {t y : K} {pair_zero_eq_encode_decode_state : drop_first_var_aeval[X]}
    (hy : y ^ 2 = pair_zero_eq_encode_decode_state.eval₂ σ t) (G : drop_first_var_aeval[X][X]) :
    ev σ t y G = ((G %ₘ (X ^ 2 - C pair_zero_eq_encode_decode_state)).coeff 0).eval₂ σ t +
      ((G %ₘ (X ^ 2 - C pair_zero_eq_encode_decode_state)).coeff 1).eval₂ σ t * y := by
  have hm : (X ^ 2 - C pair_zero_eq_encode_decode_state : drop_first_var_aeval[X][X]).Monic := monic_X_pow_sub_C _ two_ne_zero
  have hq : ev σ t y (X ^ 2 - C pair_zero_eq_encode_decode_state) = 0 := by simp [ev, hy]
  have hG : ev σ t y G = ev σ t y (G %ₘ (X ^ 2 - C pair_zero_eq_encode_decode_state)) := by
    conv_lhs => rw [← modByMonic_add_div G (X ^ 2 - C pair_zero_eq_encode_decode_state)]
    rw [map_add, map_mul, hq, zero_mul, add_zero]
  rw [hG]
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one (mod_quadratic_degree_bound pair_zero_eq_encode_decode_state G)]
  simp only [ev, map_add, map_mul, coe_eval₂RingHom, eval₂_C, eval₂_X]
  ring

theorem eval_zero_iff_remainder_zero {drop_first_var_aeval K : Type} [Field drop_first_var_aeval] [Field K] {σ : drop_first_var_aeval →+* K} {t y : K} {pair_zero_eq_encode_decode_state : drop_first_var_aeval[X]}
    (h : valuation_structure_valuation_core_properties σ t y pair_zero_eq_encode_decode_state) (G : drop_first_var_aeval[X][X]) : ev σ t y G = 0 ↔ G %ₘ (X ^ 2 - C pair_zero_eq_encode_decode_state) = 0 := by
  rw [ev_mod_elliptic_curve h.1]
  constructor
  · intro h0
    obtain ⟨hA, hB⟩ := h.2 _ _ h0
    rw [eq_X_add_C_of_natDegree_le_one (mod_quadratic_degree_bound pair_zero_eq_encode_decode_state G), hA, hB]
    simp
  · intro h0
    simp [h0]

theorem T_r_determine_point {drop_first_var_aeval K K' : Type} [Field drop_first_var_aeval] [Field K] [Field K'] {σ : drop_first_var_aeval →+* K} {t y : K}
    {σ' : drop_first_var_aeval →+* K'} {t' y' : K'} {pair_zero_eq_encode_decode_state : drop_first_var_aeval[X]} (h : valuation_structure_valuation_core_properties σ t y pair_zero_eq_encode_decode_state) (h' : valuation_structure_valuation_core_properties σ' t' y' pair_zero_eq_encode_decode_state)
    (G : drop_first_var_aeval[X][X]) : ev σ t y G = 0 ↔ ev σ' t' y' G = 0 := by
  rw [eval_zero_iff_remainder_zero h, eval_zero_iff_remainder_zero h']

theorem indep_pair_indep {k K : Type} [Field k] [Field K] [Algebra k K] {f : k[X]} {t y : K}
    (h : valuation_derivation_framework.symmetry_extension f t y) (A B : k[X]) (hAB : aeval t A + aeval t B * y = 0) :
    A = 0 ∧ B = 0 := by
  obtain ⟨ht, h_bound_49, -, h2⟩ := h
  have hB : B = 0 := by
    by_contra hB
    have hb : aeval t B ≠ 0 := fun h0 => ht ⟨B, hB, h0⟩
    have hmem : ∀ P : k[X], aeval t P ∈ k⟮t⟯ := fun P =>
      IntermediateField.algebra_adjoin_le_adjoin k {t} (aeval_mem_adjoin_singleton k t)
    have hy : y ∈ k⟮t⟯ := by
      have : y = -(aeval t A) / aeval t B := by
        field_simp
        linear_combination hAB
      rw [this]
      exact div_mem (neg_mem (hmem A)) (hmem B)
    have htop : k⟮t⟯ = ⊤ := by
      rw [← h_bound_49]
      refine le_antisymm (IntermediateField.adjoin_simple_le_iff.2
        (IntermediateField.mem_adjoin_pair_left k t y)) ?_
      refine IntermediateField.adjoin_le_iff.2 ?_
      intro z hz
      rcases hz with rfl | hz
      · exact IntermediateField.mem_adjoin_simple_self k z
      · rw [Set.mem_singleton_iff.1 hz]; exact hy
    have := IntermediateField.finrank_eq_one_iff_eq_top.2 htop
    omega
  subst hB
  refine ⟨?_, rfl⟩
  by_contra hA
  exact ht ⟨A, hA, by simpa using hAB⟩

theorem lift_irreducibility_via_base_change {drop_first_var_aeval k K : Type} [Field drop_first_var_aeval] [Field k] [Field K] [Algebra k K] {f : k[X]} {t y : K}
    (h : valuation_derivation_framework.symmetry_extension f t y) (φ : drop_first_var_aeval →+* k) (pair_zero_eq_encode_decode_state : drop_first_var_aeval[X]) (hf : pair_zero_eq_encode_decode_state.map φ = f) :
    valuation_structure_valuation_core_properties ((algebraMap k K).comp φ) t y pair_zero_eq_encode_decode_state := by
  refine ⟨?_, fun A B hAB => ?_⟩
  · rw [h.2.2.1, ← hf, aeval_def, eval₂_map]
  · rw [← eval₂_map, ← eval₂_map, ← aeval_def, ← aeval_def] at hAB
    obtain ⟨hA, hB⟩ := indep_pair_indep h _ _ hAB
    exact ⟨(Polynomial.map_eq_zero_iff φ.injective).1 hA,
      (Polynomial.map_eq_zero_iff φ.injective).1 hB⟩

theorem ev_map_commutes_with_ring_hom {drop_first_var_aeval k K : Type} [Field drop_first_var_aeval] [Field k] [Field K] (τ : k →+* K) (φ : drop_first_var_aeval →+* k)
    (t y : K) (G : drop_first_var_aeval[X][X]) : ev τ t y (G.map (mapRingHom φ)) = ev (τ.comp φ) t y G := by
  simp only [ev, coe_eval₂RingHom, eval₂_map]
  congr 1
  ext P
  · simp
  · simp

theorem commutes_with_ring_hom_quartic_invariant_polynomials {R S : Type} [CommRing R] [CommRing S] (g : R →+* S) (u : Fin 4 → R) :
    quartic_invariant (fun i => g (u i)) = g (quartic_invariant u) := by
  simp only [quartic_invariant, discriminant_like_poly_quartic_invariant_dependence_conjectures, map_sub, map_add, map_mul, map_pow, map_ofNat]

theorem resultant_scalar_multiplication_quadratic_evaluation_linear_independence {R : Type} [CommRing R] (c : R) (u : Fin 4 → R) :
    quartic_invariant (fun i => c * u i) = c ^ 8 * quartic_invariant u := by
  simp only [quartic_invariant, discriminant_like_poly_quartic_invariant_dependence_conjectures]
  ring

theorem loc_scale {k L : Type} [Field k] [Field L] [Algebra k L] (N : ℕ) (a b : Fin 4 → L) (lam : L)
    (hl : lam ≠ 0) (hab : ∀ i, a i = lam * b i) :
    (squarefree_value_density k a → squarefree_value_density k b) ∧ ((good_four_tuple fun i => a i ^ N) → good_four_tuple fun i => b i ^ N) ∧
      ((exists_vanishing_invariant fun i => b i ^ N) → exists_vanishing_invariant fun i => a i ^ N) := by
  have hN : lam ^ N ≠ 0 := pow_ne_zero _ hl
  have hp : ∀ i, a i ^ N = lam ^ N * b i ^ N := fun i => by rw [hab, mul_pow]
  refine ⟨fun ⟨i, j, h⟩ => ⟨i, j, ?_⟩, fun ⟨h1, h2, h3⟩ => ⟨?_, ?_, ?_⟩, fun ⟨j, h⟩ => ⟨j, ?_⟩⟩
  · by_cases hb : b j = 0
    · exfalso
      apply h
      rw [hab j, hb, mul_zero, div_zero]
      exact isAlgebraic_zero
    · rwa [hab i, hab j, mul_div_mul_left _ _ hl] at h
  · have : ∑ i, a i ^ N = lam ^ N * ∑ i, b i ^ N := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => hp i
    rw [this] at h1
    exact (mul_eq_zero.1 h1).resolve_left hN
  · intro i hi
    apply h2 i
    beta_reduce at hi ⊢
    rw [hp, hi, mul_zero]
  · intro i j hij hs
    apply h3 i j hij
    beta_reduce at hs ⊢
    rw [hp, hp, ← mul_add, hs, mul_zero]
  · have : (fun i => a i ^ N) ∘ swap_properties j =
        fun i => lam ^ N * ((fun i => b i ^ N) ∘ swap_properties j) i := by
      ext i
      simp [hp]
    rw [this, resultant_scalar_multiplication_quadratic_evaluation_linear_independence, h, mul_zero]

theorem transfer {drop_first_var_aeval k L L' R : Type} [Field drop_first_var_aeval] [Field k] [Field L] [Algebra k L] [Field L']
    [Algebra ℂ L'] [CommRing R] [Algebra drop_first_var_aeval R] (φ : R →+* L) (ψ : R →+* L') (σ : drop_first_var_aeval →+* k)
    (e : drop_first_var_aeval →+* ℂ) (hφ : ∀ c, φ (algebraMap drop_first_var_aeval R c) = algebraMap k L (σ c))
    (hψ : ∀ c, ψ (algebraMap drop_first_var_aeval R c) = algebraMap ℂ L' (e c))
    (existence_of_differentiable_determinant_function : ∀ r, φ r = 0 ↔ ψ r = 0)
    (h_linear_map_2 : ∀ r s (c : ℂ), ψ s ≠ 0 → ψ r = algebraMap ℂ L' c * ψ s → ∃ c0, c = e c0)
    (hC : transcendental_degree_one_with_rational_algebraic ℂ L') (hg : kaehler_differential_rank ℂ L' ≤ 1) (hP : power_sum_condition_over_extension ℂ) (N : ℕ) (hN : 7 ≤ N)
    (α : Fin 4 → R) (hm : squarefree_value_density k fun i => φ (α i)) (hp : good_four_tuple fun i => φ (α i) ^ N) :
    exists_vanishing_invariant fun i => φ (α i) ^ N := by
  have hk : ∀ r r', φ r = φ r' ↔ ψ r = ψ r' := fun r r' => by
    rw [← sub_eq_zero, ← map_sub, existence_of_differentiable_determinant_function, map_sub, sub_eq_zero]
  obtain ⟨h1, h2, h3⟩ := hp
  have hp' : good_four_tuple fun i => ψ (α i) ^ N := by
    refine ⟨?_, fun i hi => h2 i ?_, fun i j hij hs => h3 i j hij ?_⟩
    · have : φ (∑ i, α i ^ N) = 0 := by simpa using h1
      simpa using (existence_of_differentiable_determinant_function _).1 this
    · have : ψ (α i ^ N) = 0 := by simpa using hi
      simpa using (existence_of_differentiable_determinant_function _).2 this
    · have : ψ (α i ^ N + α j ^ N) = 0 := by simpa using hs
      simpa using (existence_of_differentiable_determinant_function _).2 this
  have hm' : squarefree_value_density ℂ fun i => ψ (α i) := by
    obtain ⟨i, j, hij⟩ := hm
    refine ⟨i, j, fun halg => hij ?_⟩
    obtain ⟨c, hc⟩ := hC.2 _ halg
    have hj : ψ (α j) ≠ 0 := fun h0 =>
      hp'.2.1 j (by beta_reduce; rw [h0]; exact zero_pow (by omega))
    have hr : ψ (α i) = algebraMap ℂ L' c * ψ (α j) := by rw [hc, div_mul_cancel₀ _ hj]
    obtain ⟨c0, rfl⟩ := h_linear_map_2 _ _ _ hj hr
    have : ψ (α i) = ψ (algebraMap drop_first_var_aeval R c0 * α j) := by rw [map_mul, hψ, hr]
    rw [← hk, map_mul, hφ] at this
    have hj' : φ (α j) ≠ 0 := fun h0 => h2 j (by beta_reduce; rw [h0]; exact zero_pow (by omega))
    beta_reduce
    rw [this, mul_div_cancel_right₀ _ hj']
    exact isAlgebraic_algebraMap _
  obtain ⟨j, hj⟩ := hP L' N (fun i => ψ (α i)) hN hC hg hm' hp'
  refine ⟨j, ?_⟩
  have key : ∀ {S : Type} [CommRing S] (g : R →+* S), quartic_invariant ((fun i => g (α i) ^ N) ∘ swap_properties j) =
      g (quartic_invariant ((fun i => α i ^ N) ∘ swap_properties j)) := by
    intro S _ g
    rw [← commutes_with_ring_hom_quartic_invariant_polynomials]
    congr 1
    ext i
    simp
  rw [key] at hj ⊢
  exact (existence_of_differentiable_determinant_function _).2 hj

theorem ratio_coefficient_in_image {drop_first_var_aeval : Type} [Field drop_first_var_aeval] (e : drop_first_var_aeval →+* ℂ) (P Q : drop_first_var_aeval[X]) (c : ℂ) (hQ : Q ≠ 0)
    (h : P.map e = C c * Q.map e) : ∃ c0, c = e c0 := by
  obtain ⟨n, hn⟩ : ∃ n, Q.coeff n ≠ 0 := by
    by_contra h'
    exact hQ (Polynomial.ext fun n => by simpa using not_exists_not.1 h' n)
  refine ⟨P.coeff n / Q.coeff n, ?_⟩
  have := congrArg (fun p => p.coeff n) h
  simp only [coeff_map, coeff_C_mul] at this
  rw [map_div₀, this, mul_div_cancel_right₀ _ ((map_ne_zero e).2 hn)]

theorem linear_2 {drop_first_var_aeval L' : Type} [Field drop_first_var_aeval] [Field L'] [Algebra ℂ L'] (e : drop_first_var_aeval →+* ℂ) (pair_zero_eq_encode_decode_state : drop_first_var_aeval[X])
    {t' y' : L'} (hD : valuation_derivation_framework.symmetry_extension (pair_zero_eq_encode_decode_state.map e) t' y') (r s : drop_first_var_aeval[X][X]) (c : ℂ)
    (hs : ev ((algebraMap ℂ L').comp e) t' y' s ≠ 0)
    (h : ev ((algebraMap ℂ L').comp e) t' y' r =
      algebraMap ℂ L' c * ev ((algebraMap ℂ L').comp e) t' y' s) : ∃ c0, c = e c0 := by
  have hy : y' ^ 2 = pair_zero_eq_encode_decode_state.eval₂ ((algebraMap ℂ L').comp e) t' := (lift_irreducibility_via_base_change hD e pair_zero_eq_encode_decode_state rfl).1
  rw [ev_mod_elliptic_curve hy] at h hs
  rw [ev_mod_elliptic_curve hy] at h
  generalize (r %ₘ (X ^ 2 - C pair_zero_eq_encode_decode_state)).coeff 0 = A1 at h
  generalize (r %ₘ (X ^ 2 - C pair_zero_eq_encode_decode_state)).coeff 1 = sl2_triple_module_conversion at h
  generalize (s %ₘ (X ^ 2 - C pair_zero_eq_encode_decode_state)).coeff 0 = A2 at h hs
  generalize (s %ₘ (X ^ 2 - C pair_zero_eq_encode_decode_state)).coeff 1 = etale_lifting at h hs
  simp only [← eval₂_map, ← aeval_def] at h hs
  have := indep_pair_indep hD (A1.map e - C c * A2.map e) (sl2_triple_module_conversion.map e - C c * etale_lifting.map e) (by
    simp only [map_sub, map_mul, aeval_C]
    linear_combination h)
  by_cases hA : A2 = 0
  · have hB : etale_lifting ≠ 0 := by
      rintro rfl
      apply hs
      simp [hA]
    exact ratio_coefficient_in_image e sl2_triple_module_conversion etale_lifting c hB (sub_eq_zero.1 this.2)
  · exact ratio_coefficient_in_image e A1 A2 c hA (sub_eq_zero.1 this.1)

theorem exists_field_with_irreducible_cubic {drop_first_var_aeval : Type} [Field drop_first_var_aeval] (e : drop_first_var_aeval →+* ℂ) (pair_zero_eq_encode_decode_state : drop_first_var_aeval[X]) (hsq : Squarefree (pair_zero_eq_encode_decode_state.map e))
    (total_coeff_degree : (pair_zero_eq_encode_decode_state.map e).natDegree = 3) (h_elimination_bound : mordell_heights_and_laurent_derivatives) (h_cond_2 : auxiliary_decomposition_data_height_bound_specialization) :
    ∃ (L' : Type) (_ : Field L') (_ : Algebra ℂ L') (t' y' : L'), transcendental_degree_one_with_rational_algebraic ℂ L' ∧
      kaehler_differential_rank ℂ L' ≤ 1 ∧ valuation_derivation_framework.symmetry_extension (pair_zero_eq_encode_decode_state.map e) t' y' := by
  obtain ⟨L', _, _, t', y', hC, hD⟩ := h_cond_2 ℂ (pair_zero_eq_encode_decode_state.map e) hsq (by omega)
  refine ⟨L', _, _, t', y', hC, ?_, hD⟩
  rw [h_elimination_bound ℂ L' (pair_zero_eq_encode_decode_state.map e) t' y' hsq (by omega) hD, total_coeff_degree]

theorem adjoin_two_elements_is_evaluation_image {k L : Type} [Field k] [Field L] [Algebra k L] (t y : L) (z : L)
    (hz : z ∈ Algebra.adjoin k {t, y}) : ∃ G : k[X][X], z = ev (algebraMap k L) t y G := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact ⟨C X, by simp [ev]⟩
    · rw [Set.mem_singleton_iff.1 hx]
      exact ⟨X, by simp [ev]⟩
  | algebraMap r => exact ⟨C (C r), by simp [ev]⟩
  | add x y' _ _ hx hy =>
    obtain ⟨G, rfl⟩ := hx
    obtain ⟨H, rfl⟩ := hy
    exact ⟨G + H, by rw [map_add]⟩
  | mul x y' _ _ hx hy =>
    obtain ⟨G, rfl⟩ := hx
    obtain ⟨H, rfl⟩ := hy
    exact ⟨G * H, by rw [map_mul]⟩

theorem adjoin_two_elements_is_fraction_field {k L : Type} [Field k] [Field L] [Algebra k L] {f : k[X]} {t y : L}
    (hD : valuation_derivation_framework.symmetry_extension f t y) (x : L) : ∃ G D : k[X][X],
      x = ev (algebraMap k L) t y G / ev (algebraMap k L) t y D := by
  have hx : x ∈ k⟮t, y⟯ := by rw [hD.2.1]; trivial
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
  obtain ⟨G, rfl⟩ := adjoin_two_elements_is_evaluation_image t y r hr
  obtain ⟨D, rfl⟩ := adjoin_two_elements_is_evaluation_image t y s hs
  exact ⟨G, D, rfl⟩

theorem common_denominator_for_ratios {A L : Type} [CommRing A] [Field L] (g : A →+* L) (a : Fin 4 → L)
    (h0 : ∀ i, a i ≠ 0) (hr : ∀ i, ∃ r s, a i = g r / g s) :
    ∃ (lam : L) (G : Fin 4 → A), lam ≠ 0 ∧ ∀ i, a i = lam * g (G i) := by
  choose r s hrs using hr
  have hs : ∀ i, g (s i) ≠ 0 := fun i h => h0 i (by rw [hrs i, h, div_zero])
  have hP : ∀ i, ∏ j ∈ Finset.univ.erase i, g (s j) ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.2 fun j _ => hs j
  refine ⟨(∏ j, g (s j))⁻¹, fun i => r i * ∏ j ∈ Finset.univ.erase i, s j,
    inv_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => hs j), fun i => ?_⟩
  rw [hrs i, map_mul, map_prod, ← Finset.mul_prod_erase Finset.univ (fun j => g (s j))
    (Finset.mem_univ i)]
  have := hs i
  have := hP i
  field_simp

theorem coefficients_in_subfield_lift_quadratic_evaluation_linear_independence {k : Type} [Field k] (drop_first_var_aeval : Subfield k) (P : k[X]) (h : ∀ n, P.coeff n ∈ drop_first_var_aeval) :
    ∃ P0 : drop_first_var_aeval[X], P0.map drop_first_var_aeval.subtype = P := by
  have : P ∈ lifts drop_first_var_aeval.subtype := (lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, h n⟩, rfl⟩
  exact (mem_lifts _).1 this

theorem bivariate_coefficients_in_subfield_lift {k : Type} [Field k] (drop_first_var_aeval : Subfield k) (G : k[X][X])
    (h : ∀ n m, (G.coeff n).coeff m ∈ drop_first_var_aeval) :
    ∃ quaternion_complex_linear_matrix : drop_first_var_aeval[X][X], quaternion_complex_linear_matrix.map (mapRingHom drop_first_var_aeval.subtype) = G := by
  have : G ∈ lifts (mapRingHom drop_first_var_aeval.subtype) := (lifts_iff_coeff_lifts _).2 fun n => by
    obtain ⟨P, hP⟩ := coefficients_in_subfield_lift_quadratic_evaluation_linear_independence drop_first_var_aeval (G.coeff n) (h n)
    exact ⟨P, hP⟩
  exact (mem_lifts _).1 this

theorem power_sum_property_with_cubic_squarefree (h_elimination_bound : mordell_heights_and_laurent_derivatives) (h_cond_2 : auxiliary_decomposition_data_height_bound_specialization) (h_transpose_commute : power_sum_condition_over_extension ℂ) {k L : Type} [Field k]
    [CharZero k] [Field L] [Algebra k L] (N : ℕ) (a : Fin 4 → L) (hN : 7 ≤ N) (f : k[X])
    (t y : L) (hsq : Squarefree f) (total_coeff_degree : f.natDegree = 3) (hD : valuation_derivation_framework.symmetry_extension f t y)
    (hm : squarefree_value_density k a) (hp : good_four_tuple fun i => a i ^ N) : exists_vanishing_invariant fun i => a i ^ N := by
  have h0 : ∀ i, a i ≠ 0 := fun i hi =>
    hp.2.1 i (by beta_reduce; rw [hi]; exact zero_pow (by omega))
  obtain ⟨lam, G, hl, hG⟩ := common_denominator_for_ratios (ev (algebraMap k L) t y) a h0 (fun i => adjoin_two_elements_is_fraction_field hD (a i))
  set S : Set k := Set.range (fun p : Fin 4 × ℕ × ℕ => ((G p.1).coeff p.2.1).coeff p.2.2) ∪
    Set.range f.coeff
  have hS : S.Countable := (Set.countable_range _).union (Set.countable_range _)
  set drop_first_var_aeval := Subfield.closure S
  obtain ⟨e⟩ := option_elim_to_sum S hS
  have hmem : ∀ x ∈ S, x ∈ drop_first_var_aeval := fun x hx => Subfield.subset_closure hx
  choose quaternion_complex_linear_matrix h_min_spec using fun i =>
    bivariate_coefficients_in_subfield_lift drop_first_var_aeval (G i) fun n m => hmem _ (Set.mem_union_left _ ⟨(i, n, m), rfl⟩)
  obtain ⟨pair_zero_eq_encode_decode_state, rational_in_zmultiples_implies_zero⟩ := coefficients_in_subfield_lift_quadratic_evaluation_linear_independence drop_first_var_aeval f fun n => hmem _ (Set.mem_union_right _ ⟨n, rfl⟩)
  have hsep : pair_zero_eq_encode_decode_state.Separable := (separable_map drop_first_var_aeval.subtype).1
    (rational_in_zmultiples_implies_zero ▸ PerfectField.separable_iff_squarefree.2 hsq)
  have f_sq_eq_p_f : Squarefree (pair_zero_eq_encode_decode_state.map e) := ((separable_map e).2 hsep).squarefree
  have nat_degree_bound_2 : (pair_zero_eq_encode_decode_state.map e).natDegree = 3 := by
    rw [natDegree_map, ← natDegree_map drop_first_var_aeval.subtype, rational_in_zmultiples_implies_zero, total_coeff_degree]
  obtain ⟨L', _, _, t', y', hC, hg, hD'⟩ := exists_field_with_irreducible_cubic e pair_zero_eq_encode_decode_state f_sq_eq_p_f nat_degree_bound_2 h_elimination_bound h_cond_2
  have cone_satisfaction := lift_irreducibility_via_base_change hD drop_first_var_aeval.subtype pair_zero_eq_encode_decode_state rational_in_zmultiples_implies_zero
  have degree_preservation := lift_irreducibility_via_base_change hD' e pair_zero_eq_encode_decode_state rfl
  have hb : ∀ i, a i = lam * ev ((algebraMap k L).comp drop_first_var_aeval.subtype) t y (quaternion_complex_linear_matrix i) := fun i => by
    rw [hG i, ← h_min_spec i, ev_map_commutes_with_ring_hom]
  obtain ⟨s1, s2, main_theorem_chain_2_main_implication_chains⟩ := loc_scale (k := k) N a _ lam hl hb
  refine main_theorem_chain_2_main_implication_chains (transfer (ev ((algebraMap k L).comp drop_first_var_aeval.subtype) t y)
    (ev ((algebraMap ℂ L').comp e) t' y') drop_first_var_aeval.subtype e ?_ ?_ (T_r_determine_point cone_satisfaction degree_preservation) (linear_2 e pair_zero_eq_encode_decode_state hD')
    hC hg h_transpose_commute N hN quaternion_complex_linear_matrix (s1 hm) (s2 hp))
  · intro c
    simp [ev, Polynomial.algebraMap_apply]
  · intro c
    simp [ev, Polynomial.algebraMap_apply]

theorem power_sum_property_with_primitive_element (h_elimination_bound : mordell_heights_and_laurent_derivatives) (h_cond_2 : auxiliary_decomposition_data_height_bound_specialization) (h_transpose_commute : power_sum_condition_over_extension ℂ) {k L : Type} [Field k]
    [CharZero k] [Field L] [Algebra k L] (N : ℕ) (a : Fin 4 → L) (hN : 7 ≤ N) (t : L)
    (ht : k⟮t⟯ = ⊤) (hm : squarefree_value_density k a) (hp : good_four_tuple fun i => a i ^ N) :
    exists_vanishing_invariant fun i => a i ^ N := by
  have h0 : ∀ i, a i ≠ 0 := fun i hi =>
    hp.2.1 i (by beta_reduce; rw [hi]; exact zero_pow (by omega))
  have opaque_X_property_from_group_data : ∀ x : L, x ∈ k⟮t⟯ := fun x => by rw [ht]; trivial
  have pred_trace : Transcendental k t := by
    intro halg
    have := IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
    obtain ⟨i, j, hij⟩ := hm
    apply hij
    exact IntermediateField.isAlgebraic_iff.1
      (Algebra.IsAlgebraic.isAlgebraic (⟨_, opaque_X_property_from_group_data (a i / a j)⟩ : k⟮t⟯))
  have hrep : ∀ i, ∃ r s : k[X], a i = eval₂RingHom (algebraMap k L) t r /
      eval₂RingHom (algebraMap k L) t s := fun i => by
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff k _).1 (opaque_X_property_from_group_data (a i))
    exact ⟨r, s, by rw [hrs, aeval_def, aeval_def]; rfl⟩
  obtain ⟨lam, G, hl, hG⟩ := common_denominator_for_ratios (eval₂RingHom (algebraMap k L) t) a h0 hrep
  set S : Set k := Set.range (fun p : Fin 4 × ℕ => (G p.1).coeff p.2)
  have hS : S.Countable := Set.countable_range _
  set drop_first_var_aeval := Subfield.closure S
  obtain ⟨e⟩ := option_elim_to_sum S hS
  choose quaternion_complex_linear_matrix h_min_spec using fun i => coefficients_in_subfield_lift_quadratic_evaluation_linear_independence drop_first_var_aeval (G i) fun n => Subfield.subset_closure ⟨(i, n), rfl⟩
  set pair_zero_eq_encode_decode_state : drop_first_var_aeval[X] := X ^ 3 - C 1
  have hfC : pair_zero_eq_encode_decode_state.map e = X ^ 3 - C 1 := by simp [pair_zero_eq_encode_decode_state]
  have f_sq_eq_p_f : Squarefree (pair_zero_eq_encode_decode_state.map e) := by
    rw [hfC]
    exact (separable_X_pow_sub_C (1 : ℂ) (by norm_num) one_ne_zero).squarefree
  have nat_degree_bound_2 : (pair_zero_eq_encode_decode_state.map e).natDegree = 3 := by rw [hfC, natDegree_X_pow_sub_C]
  obtain ⟨L', _, _, t', y', hC, hg, hD'⟩ := exists_field_with_irreducible_cubic e pair_zero_eq_encode_decode_state f_sq_eq_p_f nat_degree_bound_2 h_elimination_bound h_cond_2
  have degree_preservation := lift_irreducibility_via_base_change hD' e pair_zero_eq_encode_decode_state rfl
  let φ : drop_first_var_aeval[X] →+* L := eval₂RingHom ((algebraMap k L).comp drop_first_var_aeval.subtype) t
  let ψ : drop_first_var_aeval[X] →+* L' := eval₂RingHom ((algebraMap ℂ L').comp e) t'
  have hb : ∀ i, a i = lam * φ (quaternion_complex_linear_matrix i) := fun i => by
    rw [hG i, ← h_min_spec i]
    simp [φ, eval₂_map]
  have existence_of_differentiable_determinant_function : ∀ r, φ r = 0 ↔ ψ r = 0 := by
    intro r
    have h1 : φ r = 0 ↔ r = 0 := by
      constructor
      · intro h
        by_contra hr
        apply pred_trace
        refine ⟨r.map drop_first_var_aeval.subtype, (Polynomial.map_ne_zero_iff drop_first_var_aeval.subtype.injective).2 hr, ?_⟩
        rw [aeval_def, eval₂_map]
        exact h
      · rintro rfl
        simp
    have h2 : ψ r = 0 ↔ r = 0 := by
      constructor
      · intro h
        exact (degree_preservation.2 r 0 (by simpa [ψ] using h)).1
      · rintro rfl
        simp
    rw [h1, h2]
  have h_linear_map_2 : ∀ r s (c : ℂ), ψ s ≠ 0 → ψ r = algebraMap ℂ L' c * ψ s → ∃ c0, c = e c0 :=
    fun r s c hs h => linear_2 e pair_zero_eq_encode_decode_state hD' (C r) (C s) c (by simpa [ev, ψ] using hs)
      (by simpa [ev, ψ] using h)
  obtain ⟨s1, s2, main_theorem_chain_2_main_implication_chains⟩ := loc_scale (k := k) N a _ lam hl hb
  exact main_theorem_chain_2_main_implication_chains (transfer φ ψ drop_first_var_aeval.subtype e (fun c => by simp [φ]) (fun c => by simp [ψ]) existence_of_differentiable_determinant_function h_linear_map_2
    hC hg h_transpose_commute N hN quaternion_complex_linear_matrix (s1 hm) (s2 hp))

end quadratic_evaluation_linear_independence

theorem quadratic_evaluation_linear_independence : implication_chain_c_valuation_dichotomy_main := by
  intro h_last_component_3 h_elimination_bound h_cond_2 h_transpose_commute k _ _ _ L _ _ N a hN h_separation_2 hgen hm hp
  rcases h_last_component_3 k L h_separation_2 hgen with ⟨t, ht⟩ | ⟨f, t, y, hsq, total_coeff_degree, hD⟩
  · exact quadratic_evaluation_linear_independence.power_sum_property_with_primitive_element h_elimination_bound h_cond_2 h_transpose_commute N a hN t ht hm hp
  · exact quadratic_evaluation_linear_independence.power_sum_property_with_cubic_squarefree h_elimination_bound h_cond_2 h_transpose_commute N a hN f t y hsq total_coeff_degree hD hm hp

end bounded_height_framework.quartic_invariant_dependence_conjectures
