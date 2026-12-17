import Proofs.height_proportionality_relation
import Proofs.voronoi_lattice_morphism

namespace matrix_quadratic_forms_2.height_approximation_main

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix shimura_data_matrix_quadratic_forms

namespace ultraproduct_transfer_framework

section section_label_2

variable {g : ℕ}

noncomputable def matrix_real_linear_map (Ω : Matrix (Fin g) (Fin g) ℂ) : V (Fin g) →ₗ[ℝ] (Fin g → ℂ) where
  toFun := affine_transform Ω
  map_add' a b := by
    ext i
    simp only [affine_transform, cast_to_complex, mulVec, dotProduct, Prod.fst_add, Prod.snd_add, Pi.add_apply, Complex.ofReal_add, mul_add,
      Finset.sum_add_distrib]
    ring
  map_smul' t a := by
    ext i
    simp only [affine_transform, cast_to_complex, mulVec, dotProduct, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_mul, RingHom.id_apply, Complex.real_smul, Pi.add_apply, Finset.mul_sum, mul_add]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

theorem matrix_real_linear_map_coeq (Ω : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) : matrix_real_linear_map Ω a = affine_transform Ω a := rfl

theorem matrix_real_linear_map_injective {Ω : Matrix (Fin g) (Fin g) ℂ} (h : symmetric_positive_definite_imaginary Ω) : Function.Injective (matrix_real_linear_map Ω) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  have h1 : a.1 = 0 := by
    have hm : (Ω.map Complex.im) *ᵥ a.1 = 0 := by
      ext i
      have := congrArg Complex.im (congrFun ha i)
      simpa [matrix_real_linear_map_coeq, affine_transform, cast_to_complex, mulVec, dotProduct, Complex.im_sum, Complex.mul_im] using this
    by_contra kernel_nonzero
    have := h.2.dotProduct_mulVec_pos kernel_nonzero
    rw [hm, dotProduct_zero] at this
    exact lt_irrefl _ this
  have h2 : a.2 = 0 := by
    ext i
    have := congrFun ha i
    simp only [matrix_real_linear_map_coeq, affine_transform, cast_to_complex, h1, Pi.add_apply, Pi.zero_apply] at this
    simpa [mulVec, dotProduct, cast_to_complex] using this
  exact Prod.ext h1 h2

theorem finrank_V_eq_finrank_complex : Module.finrank ℝ (V (Fin g)) = Module.finrank ℝ (Fin g → ℂ) := by
  simp [Module.finrank_prod, Module.finrank_pi_fintype, Complex.finrank_real_complex]
  ring

noncomputable def matrix_linear_equiv {Ω : Matrix (Fin g) (Fin g) ℂ} (h : symmetric_positive_definite_imaginary Ω) : V (Fin g) ≃ₗ[ℝ] (Fin g → ℂ) :=
  LinearEquiv.ofBijective (matrix_real_linear_map Ω) ⟨matrix_real_linear_map_injective h,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank finrank_V_eq_finrank_complex).1 (matrix_real_linear_map_injective h)⟩

noncomputable def scaled_gamma_def {Ω : Matrix (Fin g) (Fin g) ℂ} (h : symmetric_positive_definite_imaginary Ω) : V (Fin g) →ₗ[ℝ] V (Fin g) :=
  (matrix_linear_equiv h).symm.toLinearMap ∘ₗ (Complex.I • LinearMap.id) ∘ₗ (matrix_linear_equiv h).toLinearMap

theorem complex_structure_map_action {Ω : Matrix (Fin g) (Fin g) ℂ} (h : symmetric_positive_definite_imaginary Ω) (v : V (Fin g)) :
    affine_transform Ω (scaled_gamma_def h v) = Complex.I • affine_transform Ω v := by
  have := (matrix_linear_equiv h).apply_symm_apply (Complex.I • affine_transform Ω v)
  exact this

theorem complex_structure_map_unique {Ω : Matrix (Fin g) (Fin g) ℂ} (h : symmetric_positive_definite_imaginary Ω) {v w : V (Fin g)} (hw : affine_transform Ω w = Complex.I • affine_transform Ω v) :
    w = scaled_gamma_def h v :=
  matrix_real_linear_map_injective h (by rw [matrix_real_linear_map_coeq, matrix_real_linear_map_coeq, hw, complex_structure_map_action])

theorem span_range_is_top : Submodule.span ℝ (Set.range (replace_form : pair_of_rational_vectors (Fin g) → V (Fin g))) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  have hx : x = ∑ i, x.1 i • replace_form ((Pi.single i 1, 0) : pair_of_rational_vectors (Fin g)) +
      ∑ i, x.2 i • replace_form ((0, Pi.single i 1) : pair_of_rational_vectors (Fin g)) := by
    ext j <;> simp only [replace_form, Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
      Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      simp [Pi.single_apply] <;>
      rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)] <;> simp
  rw [hx]
  exact add_mem (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))

end section_label_2

variable {g k g' k' : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : shimura_data_matrix_quadratic_forms g k Γ} {Y : shimura_data_matrix_quadratic_forms g' k' Γ}

theorem complex_structure_naturality (ψ : Hom Y X) (w : V (Fin g')) : ψ.real (scaled_gamma_def Y.symm_implies w) = scaled_gamma_def X.symm_implies (ψ.real w) := by
  obtain ⟨N, hN⟩ := ψ.linear
  refine complex_structure_map_unique X.symm_implies ?_
  rw [hN, complex_structure_map_action, hN, mulVec_smul]

def rational_submodule_of_morphism (φ : Hom Y X) : Submodule ℚ (pair_of_rational_vectors (Fin g)) := ⨆ ρ : Hom X X, LinearMap.range (ρ.comp φ).bounded_degree_polynomial_representation_height_integrality_etal

theorem composed_map_in_span (φ : Hom Y X) (ρ : Hom X X) (w : V (Fin g')) :
    ρ.real (φ.real w) ∈ Submodule.span ℝ (replace_form '' (rational_submodule_of_morphism φ : Set (pair_of_rational_vectors (Fin g)))) := by
  have key : Submodule.span ℝ (Set.range (replace_form : pair_of_rational_vectors (Fin g') → V (Fin g'))) ≤
      (Submodule.span ℝ (replace_form '' (rational_submodule_of_morphism φ : Set (pair_of_rational_vectors (Fin g))))).comap (ρ.real ∘ₗ φ.real) := by
    rw [Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    refine Submodule.subset_span ⟨(ρ.comp φ).bounded_degree_polynomial_representation_height_integrality_etal c, Submodule.mem_iSup_of_mem ρ ⟨c, rfl⟩, ?_⟩
    show replace_form (ρ.bounded_degree_polynomial_representation_height_integrality_etal (φ.bounded_degree_polynomial_representation_height_integrality_etal c)) = ρ.real (φ.real (replace_form c))
    rw [φ.real_replace_form_eq, ρ.real_replace_form_eq]
  exact key (span_range_is_top ▸ Submodule.mem_top)

theorem eval_additive_on_positive_definite_manifold (a b : pair_of_rational_vectors (Fin g)) : replace_form (a + b) = replace_form a + replace_form b := map_add rational_to_vector_embedding_matrix_quadratic_forms a b

theorem eval_zero_element : replace_form (0 : pair_of_rational_vectors (Fin g)) = 0 := map_zero rational_to_vector_embedding_matrix_quadratic_forms

theorem rational_submodule_satisfies_condition (φ : Hom Y X) : imaginary_multiplication_submodule_closed X.Ω (rational_submodule_of_morphism φ) := by
  intro v ratio_le_sum_cross w hw
  rw [complex_structure_map_unique X.symm_implies hw]
  have key : Submodule.span ℝ (replace_form '' (rational_submodule_of_morphism φ : Set (pair_of_rational_vectors (Fin g)))) ≤
      (Submodule.span ℝ (replace_form '' (rational_submodule_of_morphism φ : Set (pair_of_rational_vectors (Fin g))))).comap (scaled_gamma_def X.symm_implies) := by
    rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    refine Submodule.iSup_induction _ (motive := fun u : pair_of_rational_vectors (Fin g) =>
      scaled_gamma_def X.symm_implies (replace_form u) ∈ Submodule.span ℝ (replace_form '' (rational_submodule_of_morphism φ : Set (pair_of_rational_vectors (Fin g))))) hu ?_ ?_ ?_
    · rintro ρ _ ⟨c, rfl⟩
      show scaled_gamma_def X.symm_implies (replace_form (ρ.bounded_degree_polynomial_representation_height_integrality_etal (φ.bounded_degree_polynomial_representation_height_integrality_etal c))) ∈ _
      rw [← ρ.real_replace_form_eq, ← φ.real_replace_form_eq, ← complex_structure_naturality ρ, ← complex_structure_naturality φ]
      exact composed_map_in_span φ ρ _
    · rw [eval_zero_element, map_zero]
      exact zero_mem _
    · intro x y hx hy
      rw [eval_additive_on_positive_definite_manifold, map_add]
      exact add_mem hx hy
  exact key ratio_le_sum_cross

theorem bottom_satisfies_condition : imaginary_multiplication_submodule_closed X.Ω ⊥ := by
  intro v ratio_le_sum_cross w hw
  have cons_le_sum_pairs : v = 0 := by
    simpa [eval_zero_element] using ratio_le_sum_cross
  rw [complex_structure_map_unique X.symm_implies hw, cons_le_sum_pairs, map_zero]
  exact zero_mem _

theorem scalar_mult_not_in_lattice (cut : symplectic_form_nondegeneracy) (X : shimura_data_matrix_quadratic_forms g k Γ) (a : V (Fin g)) (ν : ℕ) (g₀ : g ≠ 0)
    (w_measure : ν ≠ 0) (hs : set_determines_modular_form X (.range fun ρ : Hom X X => ρ.real a)) : ν • a ∉ X.lattice_from_period_matrix_abelian_variety_classification := by
  intro ha
  have ne : (⊥ : Submodule ℚ (pair_of_rational_vectors (Fin g))) ≠ ⊤ := by
    intro h
    have h1 : ((Pi.single ⟨0, Nat.pos_of_ne_zero g₀⟩ 1, 0) : pair_of_rational_vectors (Fin g)) ∈ (⊥ : Submodule ℚ (pair_of_rational_vectors (Fin g))) :=
      h ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at h1
    have h2 := congrArg (fun x : pair_of_rational_vectors (Fin g) => x.1 ⟨0, Nat.pos_of_ne_zero g₀⟩) h1
    simp at h2
  obtain ⟨r, r₀, scaled_lambda, F, F₀, hF, hz⟩ := cut g k Γ X ⊥ ν ne w_measure bottom_satisfies_condition
  refine F₀ (hs r r₀ scaled_lambda F hF ?_)
  rintro _ ⟨ρ, rfl⟩
  refine hz _ 0 (zero_mem _) ?_
  rw [sub_zero, ← map_nsmul]
  exact ρ.hom_preserves_voronoi ha

theorem surjective_hom_from_lattice_condition (cut : symplectic_form_nondegeneracy) (X : shimura_data_matrix_quadratic_forms g k Γ) (a : V (Fin g)) (ν : ℕ) (w_measure : ν ≠ 0)
    (hs : set_determines_modular_form X (.range fun ρ : Hom X X => ρ.real a)) (φ : Hom Y X) (b : V (Fin g'))
    (hb : ν • a - φ.real b ∈ X.lattice_from_period_matrix_abelian_variety_classification) : rational_submodule_of_morphism φ = ⊤ := by
  by_contra ne
  obtain ⟨r, r₀, scaled_lambda, F, F₀, hF, hz⟩ := cut g k Γ X (rational_submodule_of_morphism φ) ν ne w_measure (rational_submodule_satisfies_condition φ)
  refine F₀ (hs r r₀ scaled_lambda F hF ?_)
  rintro _ ⟨ρ, rfl⟩
  refine hz _ _ (composed_map_in_span φ ρ b) ?_
  rw [← map_nsmul, ← map_sub]
  exact ρ.hom_preserves_voronoi hb

def torsion_mod_lattice (X : shimura_data_matrix_quadratic_forms g k Γ) (σ : Γ) (p : ℕ) (x : pair_of_rational_vectors (Fin g)) : Prop :=
  ∃ s : ℕ, p ^ s • (X.action σ (x : pair_of_rational_vectors (Fin g) ⧸ X.lattice) - (x : pair_of_rational_vectors (Fin g) ⧸ X.lattice)) = 0

theorem torsion_mod_lattice_add {σ : Γ} {p : ℕ} {x y : pair_of_rational_vectors (Fin g)} (hx : torsion_mod_lattice X σ p x) (hy : torsion_mod_lattice X σ p y) :
    torsion_mod_lattice X σ p (x + y) := by
  obtain ⟨s, hs⟩ := hx
  obtain ⟨t, ht⟩ := hy
  refine ⟨s + t, ?_⟩
  have e₁ : ∀ z : pair_of_rational_vectors (Fin g) ⧸ X.lattice, p ^ (s + t) • z = p ^ s • p ^ t • z := fun z => by rw [pow_add, mul_smul]
  have e₂ : ∀ z : pair_of_rational_vectors (Fin g) ⧸ X.lattice, p ^ (s + t) • z = p ^ t • p ^ s • z := fun z => by
    rw [pow_add, mul_comm, mul_smul]
  rw [QuotientAddGroup.mk_add, map_add, add_sub_add_comm, smul_add, e₂, hs, e₁, ht, smul_zero, smul_zero, add_zero]

theorem torsion_mod_lattice_preserved {σ : Γ} {p : ℕ} (hp : p.Prime) (hY : Y.action_trivial_mod_p σ p) (ψ : Hom Y X) (c : pair_of_rational_vectors (Fin g')) :
    torsion_mod_lattice X σ p (ψ.bounded_degree_polynomial_representation_height_integrality_etal c) := by
  obtain ⟨m₁, integer_clearing_witness, hm₁⟩ := integral_lattice_valuation.norm_le_one_clears_denominator c
  have hm : (k' * m₁) • c ∈ Y.lattice := by
    rw [mul_smul]
    exact Y.exponent _ hm₁
  obtain ⟨s, m', hm', term_wueqvk⟩ := Nat.exists_eq_pow_mul_and_not_dvd (mul_ne_zero Y.ne_zero integer_clearing_witness) p hp.one_lt.ne'
  have frobenius_composition : Nat.Coprime (p ^ s) m' := Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.2 hm')
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 frobenius_composition
  have witt_map_eq_2 : ((k' * m₁ : ℕ) : ℤ) • c ∈ Y.lattice := by rw [natCast_zsmul]; exact hm
  have hc : c = (u * (p ^ s : ℕ) : ℤ) • c + (v * m' : ℤ) • c := by rw [← add_smul, huv, one_smul]
  have h1 : ((m' • ((u * (p ^ s : ℕ) : ℤ) • c) : pair_of_rational_vectors (Fin g')) : pair_of_rational_vectors (Fin g') ⧸ Y.lattice) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff, ← natCast_zsmul, smul_smul]
    have : ((m' : ℤ) * (u * (p ^ s : ℕ))) = u * ((k' * m₁ : ℕ) : ℤ) := by rw [term_wueqvk]; push_cast; ring
    rw [this, ← smul_smul]
    exact Y.lattice.zsmul_mem witt_map_eq_2 u
  have equiv_fixed_point_identity := ψ.action σ _ _ (hY m' _ hm' (by rw [← QuotientAddGroup.mk_nsmul]; exact h1))
  have h2 : (((p ^ s) • ((v * m' : ℤ) • c) : pair_of_rational_vectors (Fin g')) : pair_of_rational_vectors (Fin g') ⧸ Y.lattice) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff, ← natCast_zsmul, smul_smul]
    have : (((p ^ s : ℕ) : ℤ) * (v * m')) = v * ((k' * m₁ : ℕ) : ℤ) := by rw [term_wueqvk]; push_cast; ring
    rw [this, ← smul_smul]
    exact Y.lattice.zsmul_mem witt_map_eq_2 v
  obtain ⟨c', hc'⟩ := QuotientAddGroup.mk_surjective (Y.action σ ((v * m' : ℤ) • c : pair_of_rational_vectors (Fin g')))
  have eventually_exp_adjoint_decomposition := ψ.action σ _ _ hc'.symm
  have h3 : ((p ^ s • (c' - (v * m' : ℤ) • c) : pair_of_rational_vectors (Fin g')) : pair_of_rational_vectors (Fin g') ⧸ Y.lattice) = 0 := by
    rw [QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_sub, smul_sub, hc', ← map_nsmul,
      ← QuotientAddGroup.mk_nsmul, h2, map_zero, zero_sub, neg_eq_zero]
  refine ⟨s, ?_⟩
  have h4 := (QuotientAddGroup.eq_zero_iff _).2 (ψ.lattice _ ((QuotientAddGroup.eq_zero_iff _).1 h3))
  rw [map_nsmul, map_sub, QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_sub] at h4
  conv_lhs => rw [hc, map_add, QuotientAddGroup.mk_add, map_add, equiv_fixed_point_identity, eventually_exp_adjoint_decomposition]
  rw [add_sub_add_left_eq_sub]
  exact h4

theorem prime_property_lifts_to_W {φ : Hom Y X} (htop : rational_submodule_of_morphism φ = ⊤) {σ : Γ} {p : ℕ} (hp : p.Prime)
    (hY : Y.action_trivial_mod_p σ p) : X.action_trivial_mod_p σ p := by
  intro n y hn hy
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hx : x ∈ rational_submodule_of_morphism φ := htop ▸ Submodule.mem_top
  obtain ⟨s, hs⟩ : torsion_mod_lattice X σ p x := by
    refine Submodule.iSup_induction _ (motive := torsion_mod_lattice X σ p) hx ?_ ?_ ?_
    · rintro ρ _ ⟨c, rfl⟩
      exact torsion_mod_lattice_preserved hp hY (ρ.comp φ) c
    · exact ⟨0, by simp⟩
    · intro x y hx hy
      exact torsion_mod_lattice_add hx hy
  have hn' : n • (X.action σ (x : pair_of_rational_vectors (Fin g) ⧸ X.lattice) - (x : pair_of_rational_vectors (Fin g) ⧸ X.lattice)) = 0 := by
    rw [smul_sub, ← map_nsmul, hy, map_zero, sub_zero]
  have frobenius_composition : Nat.Coprime (p ^ s) n := Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.2 hn)
  have h1 : addOrderOf (X.action σ (x : pair_of_rational_vectors (Fin g) ⧸ X.lattice) - (x : pair_of_rational_vectors (Fin g) ⧸ X.lattice)) ∣ 1 :=
    frobenius_composition.gcd_eq_one ▸ Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hs) (addOrderOf_dvd_of_nsmul_eq_zero hn')
  have h2 := addOrderOf_dvd_iff_nsmul_eq_zero.1 h1
  rw [one_smul] at h2
  exact sub_eq_zero.1 h2

end ultraproduct_transfer_framework

theorem lift_to_QD : symplectic_form_nondegeneracy → ultraproduct_transfer_framework := by
  intro cut g k Γ X a ν g₀ w_measure hs
  refine ⟨ultraproduct_transfer_framework.scalar_mult_not_in_lattice cut X a ν g₀ w_measure hs, fun g' k' Y φ b hb S hY => ?_⟩
  intro e p _ ι σ γ hp hσ hγ
  exact ultraproduct_transfer_framework.prime_property_lifts_to_W (ultraproduct_transfer_framework.surjective_hom_from_lattice_condition cut X a ν w_measure hs φ b hb) Fact.out (hY e p ι σ γ hp hσ hγ)

end matrix_quadratic_forms_2.height_approximation_main
