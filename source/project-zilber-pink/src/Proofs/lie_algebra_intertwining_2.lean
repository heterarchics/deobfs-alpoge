import Proofs.lie_algebra_rat_cast

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.Top.U
open Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.Lie
variable {n m r : ℕ} {L : structure_alt_jac n} {L' : structure_alt_jac m} {α : Matrix (Fin m) (Fin n) ℚ} {J : vec_2 n ℝ} {J' : vec_2 m ℝ} {E : filtration_structure_filtration_weight_decomposition}
  {A : Matrix (Fin r) (Fin r) ℤ} {U : nat_le_mul_class n}

theorem reindexed_product_function (σ : ℂ ≃+* ℂ) (v : vec_2 n ℂ) : σ ∘ (map_int_poly_to_rat ℂ α *ᵥ v) = map_int_poly_to_rat ℂ α *ᵥ (σ ∘ v) :=
  funext fun i => by simp [map_int_poly_to_rat, mulVec, dotProduct]
theorem approx_star (v : vec_2 n ℂ) : star (map_int_poly_to_rat ℂ α *ᵥ v) = map_int_poly_to_rat ℂ α *ᵥ star v := funext fun i => by simp [map_int_poly_to_rat, mulVec, dotProduct]
theorem span_membership_via_generators {R : Type} [Field R] [CharZero R] : Submodule.span R (p_adic_val R '' (U.map α.mulVecLin : nat_le_mul_class m)) =
    (Submodule.span R (p_adic_val R '' U)).map (map_int_poly_to_rat R α).mulVecLin := by
  rw [Submodule.map_span, Submodule.map_coe, Set.image_image, Set.image_image]
  simp only [mulVecLin_apply, matrix_rat_cast_vec_mul]
theorem pair_preserved_under_map (P : root_data_structure L J E A U) (h : intertwines_ad L L' α) (left_kernel_of_one_minus_eps : map_to_real_x α * ad L ℝ J = ad L' ℝ J' * map_to_real_x α) (ne : ∀ i, map_int_poly_to_rat ℂ α *ᵥ P.e i ≠ 0)
    {U' : nat_le_mul_class m} (e : U.map α.mulVecLin = U') : ∃ P' : root_data_structure L' J' E A U', P'.μ = P.μ ∧ (P.normalization_structure → P'.normalization_structure) := by
  subst e
  have b : ∀ x y, commutator_x L' ℂ (map_int_poly_to_rat ℂ α *ᵥ x) (map_int_poly_to_rat ℂ α *ᵥ y) = map_int_poly_to_rat ℂ α *ᵥ commutator_x L ℂ x y := fun x y => ((h.bounded_of_le ℂ).commutator_x x y).symm
  have j : ∀ y, commutator_x L' ℂ (unit_conjugate J') (map_int_poly_to_rat ℂ α *ᵥ y) = map_int_poly_to_rat ℂ α *ᵥ commutator_x L ℂ (unit_conjugate J) y := fun y => by
    have q : map_int_poly_to_rat ℂ α = (map_to_real_x α).map ofRealHom := Matrix.ext fun _ _ => by simp [map_int_poly_to_rat, map_to_real_x]
    have := congrArg (fun M => M.map ofRealHom) left_kernel_of_one_minus_eps
    simp only [Matrix.map_mul, ← q] at this
    rw [commutator_x, commutator_x, mulVec_mulVec, mulVec_mulVec, ad_complex_lifts_real, ad_complex_lifts_real]
    exact congrArg (· *ᵥ y) this.symm
  have i : ∀ v : vec_2 n ℂ, (∀ k, v k ∈ E) → ∀ k, (map_int_poly_to_rat ℂ α *ᵥ v) k ∈ E := fun v a k =>
    show ∑ l, (α k l : ℂ) * v l ∈ E from sum_mem fun l _ => mul_mem (SubfieldClass.ratCast_mem E _) (a l)
  have c : ∀ W, Lie.Sub L' W → Lie.Sub L (W.comap (map_int_poly_to_rat ℂ α).mulVecLin) := fun W a x u y v =>
    (congrArg (· ∈ W) (b x y)).mp (a _ u _ v)
  refine ⟨⟨fun i => map_int_poly_to_rat ℂ α *ᵥ P.e i, fun i => map_int_poly_to_rat ℂ α *ᵥ P.f i, P.c, P.μ, P.eval_shift_hom, fun k => ⟨ne k, fun l =>
    ⟨i _ (fun l => ((P.mem k).2.1 l).1) l, i _ (fun l => ((P.mem k).2.1 l).2) l⟩, ?_⟩, fun k l => ⟨?_, fun d => ?_⟩,
    fun σ k => ?_, fun σ k l => ?_, ?_, fun W a u σ k l => ?_⟩, rfl, fun F σ => (F σ).imp_right fun a k l => ?_⟩
  · rw [approx_star, (P.mem k).2.2, mulVec_smul]
  · rw [b, b, (P.rel k l).1, mulVec_smul]
  · rw [b, (P.rel k l).2 d, mulVec_zero]
  · rw [reindexed_product_function, j, P.eigenvalue_equation_for_P_e, mulVec_smul]
  · rw [b, b, reindexed_product_function, b, P.tor, mulVec_zero]
  · refine (congrArg (IsLeast _) (span_membership_via_generators (R := ℂ))).mpr ⟨⟨?_, fun σ k => ⟨_, P.gen.1.2 σ k, (reindexed_product_function σ _).symm⟩⟩, fun W a =>
      Submodule.map_le_iff_le_comap.2 (P.gen.2 ⟨c W a.1, fun σ k => (congrArg (· ∈ W) (reindexed_product_function σ _)).mp (a.2 σ k)⟩)⟩
    rintro _ ⟨x, u, rfl⟩ _ ⟨y, v, rfl⟩
    exact ⟨_, P.gen.1.1 x u y v, (b x y).symm⟩
  · rw [reindexed_product_function, b]
    exact P.witt_ideal _ (c W a) u σ k l
  · simp only [reindexed_product_function, b, a k l, mulVec_zero, and_self]

namespace bounded_commuting_family
variable (P : root_data_structure L J E A U)
include P
theorem sub_2 : ∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U := fun x a y b => by
  obtain ⟨φ, e⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  have := P.gen.1.1 (p_adic_val ℂ x) (Submodule.subset_span ⟨x, a, rfl⟩) (p_adic_val ℂ y) (Submodule.subset_span ⟨y, b, rfl⟩)
  rw [commutator_x, ad_commutes_with_cast, matrix_rat_cast_vec_mul] at this
  exact (congrArg (· ∈ U) (funext fun i => LinearMap.congr_fun e _)).mp (span_rational_characterization.1 this φ)
theorem span_implies {β : sq_matrix n ℚ} (h : ∀ x ∈ U, β *ᵥ x = x) (i : Fin r) : map_int_poly_to_rat ℂ β *ᵥ P.e i = P.e i :=
  Submodule.span_le (p := LinearMap.eqLocus (map_int_poly_to_rat ℂ β).mulVecLin LinearMap.id).2
    (by rintro _ ⟨x, a, rfl⟩; exact (matrix_rat_cast_vec_mul β x).trans (congrArg _ (h x a))) (P.gen.1.2 (RingEquiv.refl ℂ) i)
theorem spectrum_ncard (σ : ℂ ≃+* ℂ) (i : Fin r) : σ ∘ P.e i ≠ 0 := fun h =>
  (P.mem i).1 (funext fun k => σ.map_eq_zero_iff.1 (congrFun h k))
theorem conj (σ σ' : ℂ ≃+* ℂ) (h : ∀ a ∈ E, σ' a = star (σ a)) : P.μ σ' = -P.μ σ := funext fun i => by
  have e : σ' ∘ P.e i = star (σ ∘ P.e i) := funext fun k => h _ ((P.mem i).2.1 k).1
  have s : commutator_x L ℂ (unit_conjugate J) (star (σ ∘ P.e i)) = star (commutator_x L ℂ (unit_conjugate J) (σ ∘ P.e i)) := funext fun k => by
    simp [commutator_x, ad_complex_lifts_real, mulVec, dotProduct]
  rw [P.eigenvalue_equation_for_P_e, star_smul, ← e, P.eigenvalue_equation_for_P_e] at s
  have := smul_left_injective ℂ (spectrum_ncard P σ' i) s
  have t : I * (P.μ σ' i : ℂ) = I * ((-P.μ σ i : ℤ) : ℂ) := by simpa using this
  exact Int.cast_injective (mul_left_cancel₀ I_ne_zero t)
end bounded_commuting_family
theorem nonzero_mu_component (P : root_data_structure L J E A ⊤) (a : J ∈ special_mu_set L) (b : J ≠ 0) : ∃ σ, P.μ σ ≠ 0 := not_forall.1 fun h => b (by
  have : _ ≤ LinearMap.ker (ad L ℂ (unit_conjugate J)).mulVecLin := P.gen.2 ⟨fun x u y v => by
    rw [LinearMap.mem_ker, mulVecLin_apply] at u v ⊢
    rw [commutator_x, twisted_discriminant, u, v, ad_zero_simultaneous_diagonalization_lie, zero_mulVec, mulVec_zero, add_zero], fun σ i => (P.eigenvalue_equation_for_P_e σ i).trans (by simp [h])⟩
  have z : unit_conjugate J = 0 := ad_trivial_kernel a (ext_of_mulVec_single fun i =>
    (LinearMap.mem_ker.1 (this (span_rational_characterization.2 fun _ => trivial))).trans (zero_mulVec _).symm)
  exact funext fun i => ofReal_eq_zero.1 (congrFun z i))
end almost_complex_lattice_automorphic.Top.U
