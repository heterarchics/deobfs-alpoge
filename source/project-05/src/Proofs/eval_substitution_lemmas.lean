module
public import Proofs.local_galois_implications

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.Loc
open Polynomial NumberField bounded_height_framework.height_bound_implications.Core

theorem eval_substitution_comp_ring_hom {γ ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (c : γ → ℤ) (x : ι → S) :
    f.comp (mv_eval_with_integer_and_ring_vars c x) = mv_eval_with_integer_and_ring_vars c (f ∘ x) := by
  refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
  · simp [mv_eval_with_integer_and_ring_vars]
  · rcases i with g | l <;> simp [mv_eval_with_integer_and_ring_vars]

private theorem algebra_map_comp_eval {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ) :
    (algebraMap ℚ L).comp (mv_eval_with_integer_and_ring_vars c t) = mv_eval_with_integer_and_ring_vars c (fun l => (t l : L)) := by
  rw [eval_substitution_comp_ring_hom]; congr 1

theorem eval_substitution_algebra_map_poly {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : algebraMap ℚ L (mv_eval_with_integer_and_ring_vars c t P) = mv_eval_with_integer_and_ring_vars c (fun l => (t l : L)) P := by
  rw [← RingHom.comp_apply, algebra_map_comp_eval]

private theorem eval_map_algebra_map_eq {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ)
    (P : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (x : L) :
    (P.map (mv_eval_with_integer_and_ring_vars c t)).eval₂ (algebraMap ℚ L) x = eval_mod_p c (fun l => (t l : L)) x P := by
  rw [eval₂_map, algebra_map_comp_eval]; rfl

theorem aeval_div_substitution_eq {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ)
    (P : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (D : MvPolynomial (γ ⊕ ι) ℤ) (x : L) :
    aeval x (P.map (mv_eval_with_integer_and_ring_vars c t)) / ((mv_eval_with_integer_and_ring_vars c t D : ℚ) : L) =
      eval_mod_p c (fun l => (t l : L)) x P / mv_eval_with_integer_and_ring_vars c (fun l => (t l : L)) D := by
  rw [aeval_def, eval_map_algebra_map_eq, ← eval_substitution_algebra_map_poly, eq_ratCast]

private theorem rename_comp_evaluation_eq {γ σ ν ζ φ L : Type} [Field L] [NumberField L] {δ : ℕ} (c : γ → ℤ)
    (t : σ ⊕ ν → ℚ) (t' : σ ⊕ local_state_type ν ζ φ δ → ℚ) (ht : t' ∘ sum_map_inl_x = t) :
    (mv_eval_with_integer_and_ring_vars c fun l => (t' l : L)).comp
        (MvPolynomial.rename (R := ℤ) (Sum.map id (sum_map_inl_x (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom =
      (algebraMap ℚ L).comp (mv_eval_with_integer_and_ring_vars c t) := by
  subst ht
  rw [algebra_map_comp_eval]
  refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
  · simp [mv_eval_with_integer_and_ring_vars]
  · rcases i with g | l <;> simp [mv_eval_with_integer_and_ring_vars, sum_map_inl_x]

theorem map_rename_substitution_eq {γ σ ν ζ φ L : Type} [Field L] [NumberField L] {δ : ℕ} (c : γ → ℤ)
    (t : σ ⊕ ν → ℚ) (t' : σ ⊕ local_state_type ν ζ φ δ → ℚ) (ht : t' ∘ sum_map_inl_x = t) (P : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) :
    (P.map (MvPolynomial.rename (R := ℤ) (Sum.map id (sum_map_inl_x (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom).map
      (mv_eval_with_integer_and_ring_vars c fun l => (t' l : L)) = (P.map (mv_eval_with_integer_and_ring_vars c t)).map (algebraMap ℚ L) := by
  rw [Polynomial.map_map, Polynomial.map_map, rename_comp_evaluation_eq c t t' ht]

theorem eval_substitution_X_inr {γ σ ν ζ φ L : Type} [Field L] [NumberField L] {δ : ℕ} (c : γ → ℤ)
    (t' : σ ⊕ local_state_type ν ζ φ δ → ℚ) (f : Option φ) (v : local_index_type ζ δ) :
    mv_eval_with_integer_and_ring_vars c (fun l => (t' l : L)) (MvPolynomial.X (Sum.inr (build_triple f v))) = algebraMap ℚ L (t' (build_triple f v)) := by
  rw [eq_ratCast]; simp [mv_eval_with_integer_and_ring_vars]

theorem poly_map_coefficient_match {B R : Type} [CommRing B] [CommRing R] (χ : B →+* R) (f : ℚ →+* R) {δ : ℕ}
    (u : Fin δ → B) (p : ℚ[X]) (hp : p.degree < δ) (hu : ∀ k, χ (u k) = f (p.coeff k)) :
    (∑ k : Fin δ, C (u k) * X ^ (k : ℕ)).map χ = p.map f := by
  ext n
  rw [coeff_map, coeff_map, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hn : n < δ
  · rw [Finset.sum_eq_single ⟨n, hn⟩ (fun k _ hk => ite_eq_right fun h => hk (Fin.ext h.symm))
      (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl, hu]
  · rw [Finset.sum_eq_zero fun (k : Fin δ) _ => ite_eq_right fun h : n = (k : ℕ) => hn (by rw [h]; exact k.2), map_zero,
      coeff_eq_zero_of_degree_lt (hp.trans_le (by exact_mod_cast not_lt.mp hn)), map_zero]

theorem eval2_congr_map {B B' R : Type} [CommRing B] [CommRing B'] [CommRing R] {χ : B →+* R}
    {χ' : B' →+* R} {p : B[X]} {p' : B'[X]} (hp : p.map χ = p'.map χ') (x : R) :
    p.eval₂ χ x = p'.eval₂ χ' x := by
  rw [← eval_map, hp, eval_map]

structure local_data_structure_local_embedding_approximation_2.compatible_data_structure {B B' R η ζ : Type} [CommRing B] [CommRing B'] [CommRing R] (𝒞 : local_data_structure_local_embedding_approximation_2 B η ζ)
    (χ : B →+* R) (𝒞' : local_data_structure_local_embedding_approximation_2 B' η ζ) (χ' : B' →+* R) : Prop where
  D : χ 𝒞.D = χ' 𝒞'.D
  vp : χ 𝒞.vp = χ' 𝒞'.vp
  β : χ 𝒞.β = χ' 𝒞'.β
  W : 𝒞.W.map χ = 𝒞'.W.map χ'
  be : 𝒞.be.map χ = 𝒞'.be.map χ'
  e : 𝒞.e.map χ = 𝒞'.e.map χ'
  y : ∀ j, (𝒞.y j).map χ = (𝒞'.y j).map χ'
  sc_nnreal : ∀ i, (𝒞.sc_nnreal i).map χ = (𝒞'.sc_nnreal i).map χ'
  substitution_preserves_property : ∀ i, (𝒞.substitution_preserves_property i).map χ = (𝒞'.substitution_preserves_property i).map χ'
  off_diagonal_block : ∀ i, (𝒞.off_diagonal_block i).map χ = (𝒞'.off_diagonal_block i).map χ'
  θ : ∀ i, (𝒞.θ i).map χ = (𝒞'.θ i).map χ'
  e' : ∀ i, (𝒞.e' i).map χ = (𝒞'.e' i).map χ'

section
variable {B B' R η ζ A : Type} {E : ζ → Type} [CommRing B] [CommRing B'] [CommRing R] [Fintype A]
  [∀ i, Fintype (E i)] {𝒞 : local_data_structure_local_embedding_approximation_2 B η ζ} {χ : B →+* R} {𝒞' : local_data_structure_local_embedding_approximation_2 B' η ζ} {χ' : B' →+* R}

def local_data_structure_local_embedding_approximation_2.specialization_data_local_embedding_approximation.transfer_solution_along_compatible (h : 𝒞.compatible_data_structure χ 𝒞' χ') (S : 𝒞'.specialization_data_local_embedding_approximation χ' A E) : 𝒞.specialization_data_local_embedding_approximation χ A E where
  Θ := S.Θ
  ρ := S.ρ
  s := S.s
  inj := S.inj
  transfer_solution := ⟨by rw [h.W]; exact S.transfer_solution.1, fun i => by rw [h.substitution_preserves_property i]; exact S.transfer_solution.2 i⟩
  sc_nnreal i a := (eval2_congr_map (h.sc_nnreal i) _).trans (S.sc_nnreal i a)

theorem local_data_structure_local_embedding_approximation_2.specialization_data_local_embedding_approximation.preserved_property_under_transfer (h : 𝒞.compatible_data_structure χ 𝒞' χ') (S : 𝒞'.specialization_data_local_embedding_approximation χ' A E) {k₂ : ℕ}
    (hS : S.span_relation_weighted_sum_generators k₂) : (S.transfer_solution_along_compatible h).span_relation_weighted_sum_generators k₂ := by
  obtain ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy⟩ := hS
  refine ⟨by rw [h.D]; exact h1, by rw [h.vp]; exact h2, by rw [h.β]; exact h3,
    fun i x y hxy => h4 i ?_, fun i σ => ?_, ?_⟩
  · simp only [eval2_congr_map (h.θ i)] at hxy; exact hxy
  · rw [eval2_congr_map (h.e' i)]; exact h5 i σ
  · simp only [eval2_congr_map h.e]; exact reduction_coordinate_height_dichotomy

theorem local_data_structure_local_embedding_approximation_2.specialization_data_local_embedding_approximation.preserved_under_transfer (h : 𝒞.compatible_data_structure χ 𝒞' χ') (S : 𝒞'.specialization_data_local_embedding_approximation χ' A E) {T : local_data_structure_local_embedding_approximation_3 R η ζ A E}
    (hT : (S.transfer_solution_along_compatible h).tendsto_cubic_bound T) : S.tendsto_cubic_bound T := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hT
  refine ⟨h1, h2.trans h.vp, h3.trans h.β, fun i σ => ⟨?_, ?_, ?_⟩, fun a => ⟨?_, ?_, fun j => ?_⟩⟩
  · exact (h4 i σ).1.trans (eval2_congr_map (h.θ i) _)
  · exact (h4 i σ).2.1.trans (eval2_congr_map (h.e' i) _)
  · rw [← h.D]; exact (h4 i σ).2.2.trans (eval2_congr_map (h.off_diagonal_block i) _)
  · exact (h5 a).1.trans (eval2_congr_map h.e _)
  · rw [← h.D]; exact (h5 a).2.1.trans (eval2_congr_map h.be _)
  · rw [← h.D]; exact ((h5 a).2.2 j).trans (eval2_congr_map (h.y j) _)
end

def coefficient_extraction_map_local_embedding_approximation {ζ : Type} (δ : ℕ) (θ e' : ζ → ℚ[X]) (e : ℚ[X]) (vp β : ℚ) : local_index_type ζ δ → ℚ
  | .inl (i, j, k) => (![θ i, e' i] j).coeff k
  | .inr (.inl k) => e.coeff k
  | .inr (.inr j) => ![vp, β] j

theorem loc_prop_f_main : loc_prop_f := by
  intro h_intro_89 h_swap h_padic_val_bound valuation_agreement γ σ ν η ζ φ _ _ _ _ _ 𝒜 δ k k₁ k₂ M N g D' b hk₂ h_degree_bound_17
  obtain ⟨C_times_plus_T_pow, hS⟩ := h_intro_89 γ σ ν η ζ φ 𝒜 δ k g
  obtain ⟨cN, hN⟩ := h_swap δ k₁ k₂ hk₂
  refine ⟨cN * (1 + C_times_plus_T_pow + k), fun J c t L _ _ _ ϑ Ps w existence_special_eigenvector h_product_factorization hPs => ?_⟩
  obtain ⟨A, E, _, _, _, S, a₀, V, hΘ, hA, hE, hV0, h_mul_le_mul_5, hfin, -⟩ := hS J c t L ϑ existence_special_eigenvector
  obtain ⟨w', hw'⟩ : ∃ w' : ℕ → well_typed_assignment L, ∀ p : Nat.Primes, w' p = w p :=
    ⟨fun n => if h : n.Prime then w ⟨n, h⟩ else w ⟨2, Nat.prime_two⟩, fun p => dite_eq_left p.2⟩
  have hx : ∀ i, S.ρ i (S.s i a₀) = 𝒜.a2_2 c t ϑ g i := fun i => by
    rw [← S.sc_nnreal i a₀, hΘ]; exact eval_map_algebra_map_eq c t (𝒜.sc_nnreal g i) ϑ
  obtain ⟨θ, e', e, vp, β, local_smoothness, symplectic_faithful, hq⟩ := hN L η ζ A E (trivial_polynomial_system 𝒜 g c t) S a₀ (𝒜.holds_scheme_height_bounds g)
    (Ps.image fun p : Nat.Primes => (p : ℕ)) w' (fun q => padicValNat q V) existence_special_eigenvector.field.1 hA hE
    existence_special_eigenvector.with_forms_holds.2.1 (by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨h_open_prop, hyv, evaluation_degree_bound_weighted_homogeneity_evaluation_integral, h_basis_ext⟩ := hPs p hp
      obtain ⟨h1, h2, h3, h4, h5⟩ := hfin (w p) p h_open_prop
      rw [hw' p]
      refine ⟨h_open_prop, h1, h2, h3, h4, fun j => ?_, fun i => ?_, h5, fun hc => ⟨(h_basis_ext hc).1, fun i => ?_⟩⟩
      · show (w p).valuation L (aeval (S.Θ a₀) ((𝒜.y g j).map (mv_eval_with_integer_and_ring_vars c t)) / ((mv_eval_with_integer_and_ring_vars c t 𝒜.D : ℚ) : L)) ≤
          (w p).valuation L (((p : ℕ) : L) ^ (0 : ℤ))
        rw [hΘ, aeval_div_substitution_eq, zpow_zero, map_one]; exact hyv j
      · show (w p).valuation L (aeval (S.ρ i (S.s i a₀)) ((𝒜.off_diagonal_block g i).map (mv_eval_with_integer_and_ring_vars c t)) /
          ((mv_eval_with_integer_and_ring_vars c t 𝒜.D : ℚ) : L)) ≤ (w p).valuation L (((p : ℕ) : L) ^ (0 : ℤ))
        rw [hx i, aeval_div_substitution_eq, zpow_zero, map_one]; exact evaluation_degree_bound_weighted_homogeneity_evaluation_integral i
      · rw [hx i]; exact (h_basis_ext hc).2 i)
  have hH : (cN : ℝ) * (1 + ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)),
      ((padicValNat q V : ℝ) + 1) * Real.log q) ≤ ((cN * (1 + C_times_plus_T_pow + k) : ℕ) : ℝ) * J := by
    have h_finrank_le_s := h_padic_val_bound V (Ps.image fun p : Nat.Primes => (p : ℕ)) hV0 fun q hq => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hq; exact p.2
    have hsum : ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), Real.log q ≤ k * J := by
      rw [Finset.sum_image (g := fun p : Nat.Primes => (p : ℕ)) fun a _ b _ h => Subtype.ext h]; exact h_product_factorization
    rw [← sub_nonneg]
    have left_kernel_of_one_minus_eps := existence_special_eigenvector.size.1
    have pow_le_house_pow : (0 : ℝ) ≤ cN := Nat.cast_nonneg _
    have hsplit : ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), ((padicValNat q V : ℝ) + 1) * Real.log q =
        ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), (padicValNat q V : ℝ) * Real.log q +
          ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), Real.log q := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun q _ => by ring
    rw [hsplit]; push_cast
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add (h_finrank_le_s.trans h_mul_le_mul_5) hsum) pow_le_house_pow,
      mul_le_mul_of_nonneg_left left_kernel_of_one_minus_eps pow_le_house_pow]
  refine ⟨coefficient_extraction_map_local_embedding_approximation δ θ e' e vp β, fun v => ?_,
    fun h0 => symplectic_faithful.2.2.1 (by show algebraMap ℚ L β = 0; rw [show β = 0 from h0, map_zero]),
    fun p hp => ?_, fun t' ht hY => ?_⟩
  · rcases v with ⟨i, j, k⟩ | k | j
    · fin_cases j
      · exact ((local_smoothness.1 (θ i) (by simp)).2 k).trans hH
      · exact ((local_smoothness.1 (e' i) (by simp)).2 k).trans hH
    · exact ((local_smoothness.1 e (by simp)).2 k).trans hH
    · fin_cases j
      · exact local_smoothness.2.1.trans hH
      · exact local_smoothness.2.2.trans hH
  · have hbv : aeval (S.Θ a₀) ((𝒜.be g).map (mv_eval_with_integer_and_ring_vars c t)) / ((mv_eval_with_integer_and_ring_vars c t 𝒜.D : ℚ) : L) = 𝒜.evaluate_be_over_D c t ϑ g := by
      rw [hΘ]; exact aeval_div_substitution_eq c t (𝒜.be g) 𝒜.D ϑ
    have prime_spec_base_iff := (hq p (Finset.mem_image_of_mem _ hp)).2
    rw [hw' p] at prime_spec_base_iff
    rw [← hbv]; exact prime_spec_base_iff
  · have total_coeff_degree : ∀ a ∈ Set.range θ ∪ Set.range e' ∪ {e}, a.degree < δ := fun a ha => (local_smoothness.1 a ha).1
    have hSI : (extend_polynomial_system 𝒜 δ (some g)).compatible_data_structure (mv_eval_with_integer_and_ring_vars c fun l => (t' l : L))
        ((trivial_polynomial_system 𝒜 g c t).local_data_update θ e' e vp β) (algebraMap ℚ L) :=
      { D := RingHom.congr_fun (rename_comp_evaluation_eq c t t' ht) 𝒜.D
        vp := (eval_substitution_X_inr c t' (some g) (.inr (.inr 0))).trans (by rw [hY]; rfl)
        β := (eval_substitution_X_inr c t' (some g) (.inr (.inr 1))).trans (by rw [hY]; rfl)
        W := map_rename_substitution_eq c t t' ht 𝒜.W
        be := map_rename_substitution_eq c t t' ht (𝒜.be g)
        e := poly_map_coefficient_match _ _ (fun k => MvPolynomial.X (Sum.inr (build_triple (σ := σ) (some g) (.inr (.inl k)))))
          e (total_coeff_degree e (by simp)) fun k => (eval_substitution_X_inr c t' (some g) (.inr (.inl k))).trans (by rw [hY]; rfl)
        y := fun j => map_rename_substitution_eq c t t' ht (𝒜.y g j)
        sc_nnreal := fun i => map_rename_substitution_eq c t t' ht (𝒜.sc_nnreal g i)
        substitution_preserves_property := fun i => map_rename_substitution_eq c t t' ht (𝒜.substitution_preserves_property g i)
        off_diagonal_block := fun i => map_rename_substitution_eq c t t' ht (𝒜.off_diagonal_block g i)
        θ := fun i => poly_map_coefficient_match _ _
          (fun k => MvPolynomial.X (Sum.inr (build_triple (σ := σ) (some g) (.inl (i, 0, k))))) (θ i) (total_coeff_degree _ (by simp))
          fun k => (eval_substitution_X_inr c t' (some g) (.inl (i, 0, k))).trans (by rw [hY]; rfl)
        e' := fun i => poly_map_coefficient_match _ _
          (fun k => MvPolynomial.X (Sum.inr (build_triple (σ := σ) (some g) (.inl (i, 1, k))))) (e' i) (total_coeff_degree _ (by simp))
          fun k => (eval_substitution_X_inr c t' (some g) (.inl (i, 1, k))).trans (by rw [hY]; rfl) }
    obtain ⟨-, hC⟩ := h_degree_bound_17 L (mv_eval_with_integer_and_ring_vars c fun l => (t' l : L))
    obtain ⟨hgen, hunit⟩ := hC A E ((S.local_data_update θ e' e vp β).transfer_solution_along_compatible hSI)
    have h_map_eq_9 := hgen (local_data_structure_local_embedding_approximation_2.specialization_data_local_embedding_approximation.preserved_property_under_transfer hSI _ symplectic_faithful)
    have hχ : ∀ P, mv_eval_with_integer_and_ring_vars c (fun l => (t' l : L)) P = ((mv_eval_with_integer_and_ring_vars c t' P : ℚ) : L) := fun P => by
      rw [← eval_substitution_algebra_map_poly, eq_ratCast]
    have disc_ne_zero : mv_eval_with_integer_and_ring_vars c t' D' ≠ 0 := fun h => h_map_eq_9 (by rw [hχ, h, Rat.cast_zero])
    obtain ⟨T, r, unit_factorization, intro_hypothesis, hr, hrange⟩ := hunit (isUnit_iff_ne_zero.mpr h_map_eq_9)
    refine ⟨disc_ne_zero, fun p hp a => ?_⟩
    have const_fn_bound := (hq p (Finset.mem_image_of_mem _ hp)).1 T (local_data_structure_local_embedding_approximation_2.specialization_data_local_embedding_approximation.preserved_under_transfer hSI _ unit_factorization) intro_hypothesis (r a)
      (by rw [← hrange]; exact Set.mem_range_self a)
    rw [hw' p] at const_fn_bound
    have hra : r a = ((mv_eval_with_integer_and_ring_vars c t' (b a) / mv_eval_with_integer_and_ring_vars c t' D' ^ N : ℚ) : L) := by
      have h1 := hr a
      rw [hχ, hχ] at h1
      rw [Rat.cast_div, Rat.cast_pow, eq_div_iff (pow_ne_zero _ (by exact_mod_cast disc_ne_zero)), mul_comm]
      exact h1
    rw [hra] at const_fn_bound
    by_cases hx0 : mv_eval_with_integer_and_ring_vars c t' (b a) / mv_eval_with_integer_and_ring_vars c t' D' ^ N = 0
    · simp [hx0]
    · exact (valuation_agreement L (w p) p 0 _ (hPs p hp).1 hx0).mp const_fn_bound

end bounded_height_framework.height_bound_implications.Loc
