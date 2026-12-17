import Proofs.cone_system_height
import Proofs.place_height_cone_fundamentals

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.Cone.cone_scaling_and_factorization
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

theorem cone_power_scaling_membership (h_left_kernel : system_scaling_and_embedding) {Q : System} {K : Type} [Field K] [CharZero K]
    {x : Fin Q.N → K} (hL : Q.entropy_admissibility) (hx : Q.is_cone_point x) {p₀ : Fin Q.N} (hp₀ : 0 < Q.wt p₀) (hx₀ : x p₀ = 1)
    {a : K} (ha : a ≠ 0) (p : Fin Q.N) (k : ℕ) : Q.pow x p * a ^ (k * Q.W) ∈ gen (Q.loc_scale a⁻¹ x) := by
  have h2 : ∀ q, Q.pow (Q.loc_scale a⁻¹ x) q = a⁻¹ ^ Q.W * Q.pow x q :=
    (h_left_kernel Q K K (RingHom.id K) x a⁻¹ hL hx (inv_ne_zero ha)).2.1
  have hmem : ∀ q, Q.pow (Q.loc_scale a⁻¹ x) q ∈ gen (Q.loc_scale a⁻¹ x) := by
    intro q
    unfold System.pow
    split_ifs
    · exact pow_mem (IntermediateField.subset_adjoin ℚ (Set.range (Q.loc_scale a⁻¹ x)) ⟨q, rfl⟩) _
    · exact zero_mem _
  have h1 : Q.pow x p₀ = 1 := by
    simp [System.pow, hp₀, hx₀]
  have key : Q.pow x p * a ^ (k * Q.W) =
      Q.pow (Q.loc_scale a⁻¹ x) p * (Q.pow (Q.loc_scale a⁻¹ x) p₀)⁻¹ ^ (k + 1) := by
    rw [h2, h2, h1, mul_one, inv_pow, inv_inv, ← pow_mul]
    field_simp
    ring
  rw [key]
  exact mul_mem (hmem p) (pow_mem (inv_mem (hmem p₀)) _)

theorem ring_hom_factorization_cone_scaling_and_factorization {A B C : Type} [Field A] [Field B] [Field C] (f : A →+* C) (g : B →+* C)
    (h : Set.range f ⊆ Set.range g) : ∃ k : A →+* B, ∀ a, g (k a) = f a := by
  let e : B ≃+* g.range := RingEquiv.ofBijective g.rangeRestrict
    ⟨fun b b' hb => g.injective (congrArg Subtype.val hb), g.rangeRestrict_surjective⟩
  let f' : A →+* g.range := f.codRestrict g.range fun a => RingHom.mem_range.2 (h ⟨a, rfl⟩)
  refine ⟨e.symm.toRingHom.comp f', fun a => ?_⟩
  have : e (e.symm (f' a)) = f' a := e.apply_symm_apply _
  exact congrArg Subtype.val this

theorem generated_ideal_surjectivity {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] {N : ℕ} (ι : K →+* L)
    (x z : Fin N → L) (x' z' : Fin N → K) (hr : Set.range ι = (gen (Fin.append x z) : Set L))
    (hx : ι ∘ x' = x) (hz : ι ∘ z' = z) : gen (Fin.append x' z') = ⊤ := by
  have h_zero_locus_prop : ι.toRatAlgHom '' Set.range (Fin.append x' z') = Set.range (Fin.append x z) := by
    rw [← Set.range_comp]
    congr 1
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Function.comp_apply, Fin.append_left]
      exact congrFun hx j
    · simp only [Function.comp_apply, Fin.append_right]
      exact congrFun hz j
  have height_invariance_under_field_embedding : (gen (Fin.append x' z')).map ι.toRatAlgHom = gen (Fin.append x z) := by
    rw [IntermediateField.adjoin_map, h_zero_locus_prop]
  rw [eq_top_iff]
  intro y _
  have hy : ι y ∈ (gen (Fin.append x z) : Set L) := hr ▸ ⟨y, rfl⟩
  rw [← height_invariance_under_field_embedding] at hy
  obtain ⟨y', hy', he⟩ := hy
  have coroot_commutes_with_other_e : ι y' = ι y := he
  rwa [ι.injective coroot_commutes_with_other_e] at hy'

end bounded_height_framework.height_bound_conjectures_2.Cone.cone_scaling_and_factorization
