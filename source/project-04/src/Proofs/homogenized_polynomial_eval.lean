module
public import Proofs.kahler_derivations_basis

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open AlgebraicGeometry NumberField MvPolynomial

section system_height_transfer

variable {σ R A : Type*} [CommRing R] [CommRing A]

private noncomputable def homogenize_polynomial_kahler_differential_scheme_theory (p : MvPolynomial σ R) (i : σ) (n : ℕ) :
    MvPolynomial σ R :=
  ∑ α ∈ p.support, monomial α (p.coeff α) * X i ^ (n - α.degree)

private theorem homogenized_polynomial_is_homogeneous (p : MvPolynomial σ R) (i : σ) {n : ℕ}
    (hn : p.totalDegree ≤ n) : (homogenize_polynomial_kahler_differential_scheme_theory p i n).IsHomogeneous n := by
  classical
  refine IsHomogeneous.sum _ _ _ fun α hα => ?_
  have hα' : α.degree ≤ n := le_trans (le_totalDegree hα) hn
  have h := (isHomogeneous_monomial (d := α) (p.coeff α) rfl).mul
    (isHomogeneous_X_pow i (n - α.degree))
  rwa [Nat.add_sub_cancel' hα'] at h

private theorem prod_mul_pow_degree (α : σ →₀ ℕ) (s : A) (z : σ → A) :
    (α.prod fun j e => (s * z j) ^ e) = s ^ α.degree * α.prod fun j e => z j ^ e := by
  simp only [mul_pow, Finsupp.prod_mul]
  congr 1
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]
  rfl

private theorem eval_homogenized_polynomial_kahler_differential_scheme_theory (φ : R →+* A) (p : MvPolynomial σ R) (i : σ) {n : ℕ}
    (hn : p.totalDegree ≤ n) (s : A) (z : σ → A) (hz : z i = 1) :
    eval₂ φ (fun j => s * z j) (homogenize_polynomial_kahler_differential_scheme_theory p i n) = s ^ n * eval₂ φ z p := by
  classical
  conv_rhs => rw [p.as_sum]
  simp only [homogenize_polynomial_kahler_differential_scheme_theory, ← coe_eval₂Hom, map_sum, map_mul, map_pow, eval₂Hom_X',
    eval₂Hom_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hα' : α.degree ≤ n := le_trans (le_totalDegree hα) hn
  have hs : s ^ n = s ^ α.degree * s ^ (n - α.degree) := by
    rw [← pow_add, Nat.add_sub_cancel' hα']
  rw [prod_mul_pow_degree, hz, mul_one, hs]
  ring

end system_height_transfer

namespace V_structure

variable {k : Type} [Field k] (V : V_structure k)

private theorem eval_coord_ratio_preserves_property (b : Fin (V.M + 1)) (p : MvPolynomial (Fin (V.M + 1)) k)
    {z : V.X} (hz : z ∈ (V.invert_coordinate b).1) :
    is_function_field_element z (aeval (fun i => V.coord i / V.coord b) p) :=
  (V.formal_rationality_iff b _).2 (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨p, rfl⟩) z hz

end V_structure

private theorem stalk_element_is_unit_from_function_field {Y : Scheme} [IsIntegral Y] {x : Y}
    {c : Y.presheaf.stalk x} {y : Y.functionField} (hc : algebraMap _ _ c = y) (hy : y ≠ 0)
    (hinv : is_function_field_element x y⁻¹) : IsUnit c := by
  obtain ⟨d, hd⟩ := hinv
  have h : c * d = 1 := IsFractionRing.injective (Y.presheaf.stalk x) Y.functionField (by
    rw [map_mul, map_one, hc, hd, mul_inv_cancel₀ hy])
  exact isUnit_iff_exists_inv.2 ⟨d, h⟩

theorem main_theorem_instance : homogeneous_polynomial_local_unit_factorization := by
  intro k _ _ V D x hx
  classical
  obtain ⟨b₀, hx₀⟩ := V.teichmuller_cover x
  have h_is_integral_18 : x ∉ V.X.zeroLocus (U := (V.invert_coordinate b₀).1) (D.ideal (V.invert_coordinate b₀)) := by
    rwa [← D.mem_support_iff_of_mem hx₀]
  obtain ⟨f, nat_degree_eq_d, hfx⟩ : ∃ f ∈ D.ideal (V.invert_coordinate b₀), x ∈ V.X.basicOpen f := by
    by_contra h
    push Not at h
    exact h_is_integral_18 ((Scheme.mem_zeroLocus_iff _ _ _).2 h)
  have : Nonempty (V.invert_coordinate b₀).1 := ⟨⟨x, hx₀⟩⟩
  set exponential_growth_bound_height_bound_thue_siegel : V.K := V.X.germToFunctionField (V.invert_coordinate b₀).1 f with hfK
  have germ_eq_f : ∀ z (hz : z ∈ (V.invert_coordinate b₀).1),
      algebraMap _ V.K (V.X.presheaf.germ (V.invert_coordinate b₀).1 z hz f) = exponential_growth_bound_height_bound_thue_siegel := fun z hz =>
    Scheme.algebraMap_germ_eq_germToFunctionField _ hz f
  have hmem : exponential_growth_bound_height_bound_thue_siegel ∈ Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b₀) :=
    (V.formal_rationality_iff b₀ exponential_growth_bound_height_bound_thue_siegel).1 fun z hz => ⟨_, germ_eq_f z hz⟩
  rw [Algebra.adjoin_range_eq_range_aeval] at hmem
  obtain ⟨P, hP⟩ := hmem
  replace hP : aeval (fun i => V.coord i / V.coord b₀) P = exponential_growth_bound_height_bound_thue_siegel := hP
  obtain ⟨⟨β, hβ⟩, hint⟩ :=
    IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (𝓞 k)) P.coeffs
  obtain ⟨Q, hQ⟩ :
      C (algebraMap (𝓞 k) k β) * P ∈
        Set.range (MvPolynomial.map (algebraMap (𝓞 k) k)) := by
    refine MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun a ha => ?_
    obtain ⟨α, hα, rfl⟩ := (MvPolynomial.mem_coeffs_iff).1 ha
    rw [coeff_C_mul]
    have kernel_nonzero : P.coeff α ≠ 0 := by
      intro h0
      rw [MvPolynomial.mem_support_iff, coeff_C_mul, h0, mul_zero] at hα
      exact hα rfl
    obtain ⟨r, hr⟩ := hint _ (MvPolynomial.coeff_mem_coeffs _ kernel_nonzero)
    exact ⟨r, by rw [hr, Algebra.smul_def]⟩
  have beta_ne_zero_2 : algebraMap (𝓞 k) k β ≠ 0 := by
    rw [map_ne_zero_iff _ (IsFractionRing.injective (𝓞 k) k)]
    exact nonZeroDivisors.ne_zero hβ
  set preimage_elem : V.K := algebraMap k V.K (algebraMap (𝓞 k) k β) with preimage_elem_2
  have h_ne_zero_13 : preimage_elem ≠ 0 := (map_ne_zero _).2 beta_ne_zero_2
  set n := Q.totalDegree
  have heval : ∀ m, n ≤ m → ∀ b : Fin (V.M + 1),
      aeval (fun i => V.coord i / V.coord b)
          ((homogenize_polynomial_kahler_differential_scheme_theory Q b₀ m).map (algebraMap (𝓞 k) k)) =
        (V.coord b₀ / V.coord b) ^ m * (preimage_elem * exponential_growth_bound_height_bound_thue_siegel) := by
    intro m hm b
    have h_sum_elim_eq : (fun i => V.coord i / V.coord b) =
        fun i => V.coord b₀ / V.coord b * (V.coord i / V.coord b₀) := by
      funext i
      field_simp [V.elem_map_nonzero b, V.elem_map_nonzero b₀]
    rw [aeval_def, eval₂_map, h_sum_elim_eq, eval_homogenized_polynomial_kahler_differential_scheme_theory _ _ _ hm _ _
      (div_self (V.elem_map_nonzero b₀)), ← eval₂_map, ← aeval_def, hQ, map_mul, aeval_C, hP]
  have hG : (homogenize_polynomial_kahler_differential_scheme_theory Q b₀ (n + 1)).IsHomogeneous (n + 1) :=
    homogenized_polynomial_is_homogeneous Q b₀ (Nat.le_succ n)
  have h_formally_rational : ∀ b z, z ∈ (V.invert_coordinate b).1 → is_function_field_element z preimage_elem := fun b z hz => by
    simpa [aeval_C, preimage_elem_2] using V.eval_coord_ratio_preserves_property b (C (algebraMap (𝓞 k) k β)) hz
  refine ⟨homogenize_polynomial_kahler_differential_scheme_theory Q b₀ (n + 1), n + 1, hG, ⟨⟨n + 1, hG⟩, fun z hz b hzb => ?_⟩,
    fun b hxb => ?_⟩
  · obtain ⟨cs, hcs⟩ := (V.mem_local_ring_iff_aeval b z).1 hzb b₀
    by_cases h_mem_u : z ∈ (V.invert_coordinate b₀).1
    · have h_z_eq := (D.mem_support_iff_of_mem h_mem_u).1 hz
      have hfz : V.X.presheaf.germ (V.invert_coordinate b₀).1 z h_mem_u f ∈
          IsLocalRing.maximalIdeal (V.X.presheaf.stalk z) := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
          ← Scheme.mem_basicOpen _ _ z h_mem_u]
        exact (Scheme.mem_zeroLocus_iff _ _ _).1 h_z_eq f nat_degree_eq_d
      obtain ⟨cβ, h_conjugation_transfer⟩ := h_formally_rational b z hzb
      refine ⟨cs ^ (n + 1) * cβ * V.X.presheaf.germ (V.invert_coordinate b₀).1 z h_mem_u f,
        Ideal.mul_mem_left _ _ hfz, ?_⟩
      rw [heval (n + 1) n.le_succ b, map_mul, map_mul, map_pow, hcs, h_conjugation_transfer, germ_eq_f, mul_assoc]
    · have h_in_maximal_ideal : cs ∈ IsLocalRing.maximalIdeal (V.X.presheaf.stalk z) := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        obtain ⟨d, hd⟩ := hu.exists_right_inv
        apply h_mem_u
        refine (V.mem_local_ring_iff_aeval b₀ z).2 fun i => ?_
        obtain ⟨e, he⟩ := (V.mem_local_ring_iff_aeval b z).1 hzb i
        refine ⟨e * d, ?_⟩
        have hd' : algebraMap _ V.K d = V.coord b / V.coord b₀ := by
          have h1 : algebraMap _ V.K cs * algebraMap _ V.K d = 1 := by
            rw [← map_mul, hd, map_one]
          rw [hcs] at h1
          rw [eq_div_iff (V.elem_map_nonzero b₀)]
          field_simp [V.elem_map_nonzero b, V.elem_map_nonzero b₀] at h1
          linear_combination h1
        rw [map_mul, he, hd']
        field_simp [V.elem_map_nonzero b, V.elem_map_nonzero b₀]
      obtain ⟨c₂, hc₂⟩ :=
        V.eval_coord_ratio_preserves_property b ((homogenize_polynomial_kahler_differential_scheme_theory Q b₀ n).map (algebraMap (𝓞 k) k)) hzb
      refine ⟨cs * c₂, Ideal.mul_mem_right _ _ h_in_maximal_ideal, ?_⟩
      rw [heval (n + 1) n.le_succ b, map_mul, hcs, hc₂, heval n le_rfl b, pow_succ]
      ring
  · obtain ⟨cs, hcs⟩ := (V.mem_local_ring_iff_aeval b x).1 hxb b₀
    obtain ⟨cβ, h_conjugation_transfer⟩ := h_formally_rational b x hxb
    have hus : IsUnit cs := stalk_element_is_unit_from_function_field hcs
      (div_ne_zero (V.elem_map_nonzero b₀) (V.elem_map_nonzero b)) (by
        rw [inv_div]; exact (V.mem_local_ring_iff_aeval b₀ x).1 hx₀ b)
    have c_beta_is_unit : IsUnit cβ := stalk_element_is_unit_from_function_field h_conjugation_transfer h_ne_zero_13 (by
      simpa [aeval_C, preimage_elem_2, map_inv₀] using
        V.eval_coord_ratio_preserves_property b (C (algebraMap (𝓞 k) k β)⁻¹) hxb)
    have huf : IsUnit (V.X.presheaf.germ (V.invert_coordinate b₀).1 x hx₀ f) :=
      (Scheme.mem_basicOpen _ _ x hx₀).1 hfx
    refine ⟨cs ^ (n + 1) * cβ * V.X.presheaf.germ (V.invert_coordinate b₀).1 x hx₀ f,
      ((hus.pow _).mul c_beta_is_unit).mul huf, ?_⟩
    rw [heval (n + 1) n.le_succ b, map_mul, map_mul, map_pow, hcs, h_conjugation_transfer, germ_eq_f, mul_assoc]

end bounded_height_framework.V.extended_scheme_height_properties
