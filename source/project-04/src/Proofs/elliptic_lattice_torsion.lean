module
public import Proofs.weierstrass_parametrization_2
public import Proofs.mod_p_injection_period_pair

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.torsion_rationality_and_weierstrass_parametrization

open diophantine_approximation_height_bounds Matrix WeierstrassCurve

namespace division_points_main_implication

variable {n : ℕ} [NeZero n]

theorem integer_combination_in_lattice (Λ : PeriodPair) (m k : ℤ) : m • Λ.ω₁ + k • Λ.ω₂ ∈ Λ.lattice :=
  Submodule.mem_span_pair.2 ⟨m, k, rfl⟩

theorem division_by_n_minus_correction_in_lattice (Λ : PeriodPair) (c : Fin 2 → ℤ) :
    (c 0 * Λ.ω₁ + c 1 * Λ.ω₂) / n - combined_index_map Λ (fun i => (c i : ZMod n)) ∈ Λ.lattice := by
  have fatou_component : ∀ i, (((c i : ZMod n).val : ℕ) : ℂ) = c i - n * ((c i / n : ℤ) : ℂ) := by
    intro i
    have hz : (((c i : ZMod n).val : ℕ) : ℤ) = c i - n * (c i / n) := by
      rw [ZMod.val_intCast, Int.emod_def]
    have := congrArg (Int.cast : ℤ → ℂ) hz
    push_cast at this
    exact this
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have key : (c 0 * Λ.ω₁ + c 1 * Λ.ω₂) / n - combined_index_map Λ (fun i => (c i : ZMod n)) =
      (c 0 / n : ℤ) • Λ.ω₁ + (c 1 / n : ℤ) • Λ.ω₂ := by
    simp only [combined_index_map, fatou_component, zsmul_eq_mul]
    field_simp
    ring
  rw [key]
  exact integer_combination_in_lattice Λ _ _

theorem map_additive_mod_lattice (Λ : PeriodPair) (a b : Fin 2 → ZMod n) :
    combined_index_map Λ a + combined_index_map Λ b - combined_index_map Λ (a + b) ∈ Λ.lattice := by
  have h := division_by_n_minus_correction_in_lattice (n := n) Λ (fun i => ((a i).val : ℤ) + (b i).val)
  have hc : (fun i => ((((a i).val : ℤ) + (b i).val : ℤ) : ZMod n)) = a + b := by
    funext i
    simp
  simp only [hc] at h
  convert h using 2
  simp only [combined_index_map]
  push_cast
  ring

theorem n_times_correction_in_lattice (Λ : PeriodPair) (a : Fin 2 → ZMod n) :
    n • combined_index_map Λ a ∈ Λ.lattice := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have key : n • combined_index_map Λ a = ((a 0).val : ℤ) • Λ.ω₁ + ((a 1).val : ℤ) • Λ.ω₂ := by
    simp only [combined_index_map, nsmul_eq_mul, zsmul_eq_mul]
    push_cast
    field_simp
  rw [key]
  exact integer_combination_in_lattice Λ _ _

theorem lattice_quotient_homomorphism_lift {G : Type*} [AddCommGroup G] (Λ : PeriodPair) (φ : ℂ →+ G)
    (existence_of_differentiable_determinant_function : ∀ z, φ z = 0 ↔ z ∈ Λ.lattice) (n : ℕ) [NeZero n] :
    ∃ ψ : (Fin 2 → ZMod n) →+ G, ∀ a, ψ a = φ (combined_index_map Λ a) :=
  ⟨AddMonoidHom.mk' (fun a => φ (combined_index_map Λ a)) fun a b => by
    have h := (existence_of_differentiable_determinant_function _).2 (map_additive_mod_lattice Λ a b)
    rw [map_sub, map_add, sub_eq_zero] at h
    exact h.symm, fun _ => rfl⟩

noncomputable def affine_point_map_to_complex (W : WeierstrassCurve hypothesis_bundle_discriminant_height_main) :
    W.toAffine.Point →+ (W.map (algebraMap hypothesis_bundle_discriminant_height_main ℂ)).toAffine.Point :=
  WeierstrassCurve.Affine.Point.map (W' := W) (S := hypothesis_bundle_discriminant_height_main) (Algebra.ofId hypothesis_bundle_discriminant_height_main ℂ)

theorem affine_point_map_injective (W : WeierstrassCurve hypothesis_bundle_discriminant_height_main) : Function.Injective (affine_point_map_to_complex W) :=
  WeierstrassCurve.Affine.Point.map_injective _

theorem torsion_point_in_range_of_base_change (h_transpose_eq : torsion_points_are_rational_torsion_rationality_and_weierstrass_parametrization) {W : WeierstrassCurve hypothesis_bundle_discriminant_height_main} (hΔ : W.Δ ≠ 0)
    {q : ℕ} (hq : q.Prime) (P : (W.map (algebraMap hypothesis_bundle_discriminant_height_main ℂ)).toAffine.Point) (hP : q • P = 0) :
    P ∈ (affine_point_map_to_complex W).range := by
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨0, map_zero _⟩
  · obtain ⟨⟨x', rfl⟩, y', rfl⟩ := h_transpose_eq W q x y h hΔ hq hP
    exact ⟨.some x' y' ((WeierstrassCurve.Affine.baseChange_nonsingular (W := W) (Algebra.ofId hypothesis_bundle_discriminant_height_main ℂ).injective x' y').mp h), rfl⟩

theorem gen_sub_iterate {G : Type*} [AddCommGroup G] {W : WeierstrassCurve hypothesis_bundle_discriminant_height_main}
    (ψ : G →+ (W.map (algebraMap hypothesis_bundle_discriminant_height_main ℂ)).toAffine.Point) (hψ : ∀ g, ψ g ∈ (affine_point_map_to_complex W).range) :
    ∃ e : G →+ W.toAffine.Point, ∀ g, affine_point_map_to_complex W (e g) = ψ g := by
  let E := AddMonoidHom.ofInjective (affine_point_map_injective W)
  refine ⟨E.symm.toAddMonoidHom.comp (ψ.codRestrict _ hψ), fun g => ?_⟩
  have := congrArg Subtype.val (E.apply_symm_apply ⟨ψ g, hψ g⟩)
  simp only [E, AddMonoidHom.ofInjective_apply] at this
  exact this

noncomputable def x_coordinate_shifted {W : WeierstrassCurve hypothesis_bundle_discriminant_height_main} : W.toAffine.Point → hypothesis_bundle_discriminant_height_main
  | .zero => 0
  | .some x _ _ => x + W.b₂ / 12

noncomputable def y_coordinate_doubled {W : WeierstrassCurve hypothesis_bundle_discriminant_height_main} : W.toAffine.Point → hypothesis_bundle_discriminant_height_main
  | .zero => 0
  | .some x y _ => 2 * y + W.a₁ * x + W.a₃


theorem point_coords_match_weierstrass_p {W : WeierstrassCurve hypothesis_bundle_discriminant_height_main} {Λ : PeriodPair}
    {φ : ℂ →+ (W.map (algebraMap hypothesis_bundle_discriminant_height_main ℂ)).toAffine.Point} (existence_of_differentiable_determinant_function : ∀ z, φ z = 0 ↔ z ∈ Λ.lattice)
    (complex_sign_to_zmod2 : ∀ z ∉ Λ.lattice, ∃ h, φ z = .some (Λ.weierstrassP z - (W.map (algebraMap hypothesis_bundle_discriminant_height_main ℂ)).b₂ / 12)
      ((Λ.derivWeierstrassP z - (W.map (algebraMap hypothesis_bundle_discriminant_height_main ℂ)).a₁ *
        (Λ.weierstrassP z - (W.map (algebraMap hypothesis_bundle_discriminant_height_main ℂ)).b₂ / 12) -
          (W.map (algebraMap hypothesis_bundle_discriminant_height_main ℂ)).a₃) / 2) h)
    {P : W.toAffine.Point} {z : ℂ} (hPz : affine_point_map_to_complex W P = φ z) :
    (x_coordinate_shifted P : ℂ) = Λ.weierstrassP z ∧ (y_coordinate_doubled P : ℂ) = Λ.derivWeierstrassP z := by
  by_cases hz : z ∈ Λ.lattice
  · have hP : P = 0 := affine_point_map_injective W (by rw [hPz, map_zero, (existence_of_differentiable_determinant_function z).2 hz])
    subst hP
    exact ⟨(Λ.weierstrassP_coe ⟨z, hz⟩).symm, (Λ.derivWeierstrassP_coe ⟨z, hz⟩).symm⟩
  · obtain ⟨h, hφ⟩ := complex_sign_to_zmod2 z hz
    rcases P with _ | ⟨x, y, hxy⟩
    · exact absurd ((existence_of_differentiable_determinant_function z).1 (hPz.symm.trans (map_zero _))) hz
    · rw [hφ] at hPz
      change WeierstrassCurve.Affine.Point.some (algebraMap hypothesis_bundle_discriminant_height_main ℂ x) (algebraMap hypothesis_bundle_discriminant_height_main ℂ y) _ = _
        at hPz
      obtain ⟨hx, hy⟩ := WeierstrassCurve.Affine.Point.some.inj hPz
      rw [map_b₂] at hx hy
      rw [map_a₁, map_a₃] at hy
      change algebraMap hypothesis_bundle_discriminant_height_main ℂ (x + W.b₂ / 12) = _ ∧
        algebraMap hypothesis_bundle_discriminant_height_main ℂ (2 * y + W.a₁ * x + W.a₃) = _
      simp only [map_add, map_mul, map_div₀, map_ofNat]
      constructor
      · linear_combination hx
      · linear_combination 2 * hy + algebraMap hypothesis_bundle_discriminant_height_main ℂ W.a₁ * hx

theorem galois_equiv_preserves_coordinates {W : WeierstrassCurve hypothesis_bundle_discriminant_height_main} {σ : hypothesis_bundle_discriminant_height_main ≃ₐ[ℚ] hypothesis_bundle_discriminant_height_main}
    (hW : W.map (σ : hypothesis_bundle_discriminant_height_main →+* hypothesis_bundle_discriminant_height_main) = W) {P Q : W.toAffine.Point} (hPQ : galois_conjugate_points σ P Q) :
    σ (x_coordinate_shifted P) = x_coordinate_shifted Q ∧ σ (y_coordinate_doubled P) = y_coordinate_doubled Q := by
  have hb : σ W.b₂ = W.b₂ := by simpa using congrArg WeierstrassCurve.b₂ hW
  have h1 : σ W.a₁ = W.a₁ := by simpa using congrArg WeierstrassCurve.a₁ hW
  have h3 : σ W.a₃ = W.a₃ := by simpa using congrArg WeierstrassCurve.a₃ hW
  rcases hPQ with ⟨rfl, rfl⟩ | ⟨x, y, h, h', rfl, rfl⟩
  · exact ⟨map_zero σ, map_zero σ⟩
  · simp only [x_coordinate_shifted, y_coordinate_doubled, map_add, map_mul, map_div₀, map_ofNat, hb, h1, h3]
    exact ⟨trivial, trivial⟩

end division_points_main_implication

open division_points_main_implication in
theorem trivial_self_application : division_points_main_implication := by
  intro h_intro_92 h_transpose_eq hAdd W Λ p _ hΔ hp hL
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨φ, hsurj, existence_of_differentiable_determinant_function, complex_sign_to_zmod2⟩ := h_intro_92 _ Λ hL
  have hrange : ∀ (q : ℕ) [NeZero q], q.Prime → ∀ a : Fin 2 → ZMod q,
      φ (combined_index_map Λ a) ∈ (affine_point_map_to_complex W).range := fun q _ hq a =>
    torsion_point_in_range_of_base_change h_transpose_eq hΔ hq _ (by rw [← map_nsmul, (existence_of_differentiable_determinant_function _).2 (n_times_correction_in_lattice Λ a)])
  obtain ⟨ψ, hψ⟩ := lattice_quotient_homomorphism_lift Λ φ existence_of_differentiable_determinant_function p
  obtain ⟨χ, hχ⟩ := lattice_quotient_homomorphism_lift Λ φ existence_of_differentiable_determinant_function 2
  obtain ⟨e, he⟩ := gen_sub_iterate ψ fun a => hψ a ▸ hrange p Fact.out a
  obtain ⟨T, hT⟩ := gen_sub_iterate χ fun h => hχ h ▸ hrange 2 Nat.prime_two h
  have hsum : ∀ h a, affine_point_map_to_complex W (T h + e a) = φ (sum_of_two_lattice_shifts Λ h a) := by
    intro h a
    rw [map_add, hT, he, hχ, hψ, sum_of_two_lattice_shifts, map_add]
  refine ⟨e, fun h a => x_coordinate_shifted (T h + e a), fun h a => y_coordinate_doubled (T h + e a), ?_, ?_,
    fun h a => point_coords_match_weierstrass_p existence_of_differentiable_determinant_function complex_sign_to_zmod2 (hsum h a), ?_⟩
  · intro a b hab
    have hab' := congrArg (affine_point_map_to_complex W) hab
    rw [he, he, hψ, hψ] at hab'
    exact mod_p_injection_holds p Λ a b ((existence_of_differentiable_determinant_function _).1 (by rw [map_sub, hab', sub_self]))
  · intro P hP
    obtain ⟨z, hz⟩ := hsurj (affine_point_map_to_complex W P)
    have hpz : p • z ∈ Λ.lattice := by
      rw [← existence_of_differentiable_determinant_function, map_nsmul, hz, ← map_nsmul, hP, map_zero]
    obtain ⟨m, k, main_conjunction_third_group_holds⟩ := Submodule.mem_span_pair.1 hpz
    have hn : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
    have hzeq : z = (m * Λ.ω₁ + k * Λ.ω₂) / p := by
      rw [zsmul_eq_mul, zsmul_eq_mul, nsmul_eq_mul] at main_conjunction_third_group_holds
      rw [eq_div_iff hn]
      linear_combination -main_conjunction_third_group_holds
    have hsub := division_by_n_minus_correction_in_lattice (n := p) Λ ![m, k]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsub
    rw [← hzeq] at hsub
    refine ⟨fun i => ((![m, k] i : ℤ) : ZMod p), affine_point_map_injective W ?_⟩
    rw [he, hψ, ← hz]
    have h0 := (existence_of_differentiable_determinant_function _).2 hsub
    rw [map_sub, sub_eq_zero] at h0
    exact h0.symm
  · intro σ g hW hfix hsend h a
    have h2 : 2 • T h = 0 := affine_point_map_injective W (by
      rw [map_nsmul, hT, hχ, ← map_nsmul, (existence_of_differentiable_determinant_function _).2 (n_times_correction_in_lattice Λ h), map_zero])
    have galois_conj_points : galois_conjugate_points σ (T h) (T h) := by
      rcases height_product_bound : T h with _ | ⟨u, v, huv⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · rw [height_product_bound] at h2
        obtain ⟨hu, fatou_component⟩ := hfix u v huv h2
        exact Or.inr ⟨u, v, huv, by rw [hu, fatou_component]; exact huv, rfl, by simp only [hu, fatou_component]⟩
    exact galois_equiv_preserves_coordinates hW (hAdd W σ hW _ _ _ _ galois_conj_points (hsend a))

end valuation_height_bounds_4.main_result_and_hypothesis_chain.torsion_rationality_and_weierstrass_parametrization
