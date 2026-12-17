import Proofs.galois_action_dual_pair
import Proofs.integer_matrix_zmod_facts

set_option autoImplicit false
noncomputable section
namespace complex_torus_lattice.P.bounded_dual_bound
open abelian_variety_computability CategoryTheory AlgebraicGeometry MonObj Module Matrix Multiplicative

variable {F α κ : Type} [Field F] [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]
  {i : F →+* algebraic_closure_Q_abelian_variety_classification} {G H : matrix_minor F} {t : character_type α (torus_embedding_data i G)} {t' : character_type κ (torus_embedding_data i H)}

theorem matrix_uniqueness_under_condition (ht' : exact_character_property t') {f : G ⟶ H} {a b : Matrix κ α ℤ} (ha : matrix_weighted_bound_property t t' f a)
    (hb : matrix_weighted_bound_property t t' f b) : a = b := by
  ext k l
  apply int_eq_of_eq_mod_all
  intro n
  have h := (ht' n).1 ((ha n (Pi.single l 1)).symm.trans (hb n (Pi.single l 1)))
  have h2 := congrFun (congrArg Multiplicative.toAdd h) k
  first
  | simpa [mulVec_single_one] using h2
  | simpa using h2
  | (simp [mulVec, dotProduct, Pi.single_apply] at h2; exact h2)

theorem kernel_infinite_if_nontrivial_nullvector (ht : exact_character_property t) {f : G ⟶ H} {a : Matrix κ α ℤ} (ha : matrix_weighted_bound_property t t' f a)
    {v : α → ℤ} (ratio_le_sum_cross : v ≠ 0) (hav : a *ᵥ v = 0) : ¬ (kernel i f).Finite := by
  intro hfin
  haveI := hfin.to_subtype
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    push_neg at h
    exact ratio_le_sum_cross (funext h)
  obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes (Nat.card (kernel i f) + (v j).natAbs + 1)
  let n : ℕ+ := ⟨p, hp.pos⟩
  have hn : (n : ℕ) = p := rfl
  haveI : Fact (Nat.Prime (n : ℕ)) := ⟨hp⟩
  let w : α → ZMod n := fun k => (v k : ZMod n)
  have hw : integer_matrix_cocycle (ZMod n) a *ᵥ w = 0 := by
    funext k
    have h0 := congrArg (Int.cast : ℤ → ZMod n) (congrFun hav k)
    simp only [mulVec, dotProduct, Pi.zero_apply, Int.cast_sum, Int.cast_mul, Int.cast_zero] at h0
    simp only [integer_matrix_cocycle, mulVec, dotProduct, Matrix.map_apply, w, Pi.zero_apply]
    first | exact h0 | simpa using h0
  let φ : ZMod n → kernel i f := fun c => ⟨t n (Multiplicative.ofAdd (c • w)), by
    show t n (Multiplicative.ofAdd (c • w)) ≫ f.hom.hom = 1
    rw [ha n, Matrix.mulVec_smul, hw, smul_zero, ofAdd_zero, map_one]⟩
  have hφ : Function.Injective φ := by
    intro c c' hcc
    have h1 : Multiplicative.ofAdd (c • w) = Multiplicative.ofAdd (c' • w) :=
      (ht n).1 (congrArg Subtype.val hcc)
    have h2 := congrFun (congrArg Multiplicative.toAdd h1) j
    simp only [toAdd_ofAdd, Pi.smul_apply, smul_eq_mul, w] at h2
    exact mul_right_cancel₀ (small_int_nonzero_mod_p (v j) n hj (by omega)) h2
  have hc := Nat.card_le_card_of_injective φ hφ
  rw [Nat.card_zmod] at hc
  omega

theorem injection_card_bound (ht : exact_character_property t) {f : G ⟶ H} {δ : ℕ} (hδ : 0 < δ)
    (hk : ∀ P ∈ kernel i f, P ^ δ = 1) :
    (kernel i f).encard ≤ ((δ ^ Fintype.card α : ℕ) : ℕ∞) := by
  let n : ℕ+ := ⟨δ, hδ⟩
  have hsub : kernel i f ⊆ Set.range (t n) := fun P hP =>
    MonoidHom.mem_range.mp (((ht n).2 P).2 (hk P hP))
  calc (kernel i f).encard ≤ (Set.range (t n)).encard := by
        first | exact Set.encard_le_encard hsub | exact Set.encard_mono hsub
    _ ≤ (Set.univ : Set (Multiplicative (α → ZMod n))).encard := by
        rw [← Set.image_univ]; exact Set.encard_image_le _ _
    _ = ((δ ^ Fintype.card α : ℕ) : ℕ∞) := by
        rw [Set.encard_univ]
        exact card_function_to_zmod α n

end complex_torus_lattice.P.bounded_dual_bound

open complex_torus_lattice.P.bounded_dual_bound in
theorem complex_torus_lattice.P.bounded_dual_bound_trivial : complex_torus_lattice.bounded_dual_bound := by
  intro F α κ _ _ _ _ _ i G H t t' U X Y ht ht' hD hXY hU hfin
  obtain ⟨f, hf⟩ := hfin
  obtain ⟨a, haU, integrality_from_condition, -⟩ := hD.mat f
  have hinj : ∃ a ∈ U, ∃ δ, complex_torus_lattice.vanishing_degree_property a δ := by
    rcases integer_matrix_determinant_or_torsion a with h | ⟨v, ratio_le_sum_cross, hav⟩
    · exact ⟨a, haU, h⟩
    · exact absurd hf (kernel_infinite_if_nontrivial_nullvector ht integrality_from_condition ratio_le_sum_cross hav)
  obtain ⟨b, h_exists_5, δ, h_delta_bound_15, hδ⟩ := hU hinj
  obtain ⟨f', hf'⟩ := hD.mor b h_exists_5
  obtain ⟨b', -, max_bounded, hk⟩ := hD.mat f'
  have h_place_height_2 : b' = b := matrix_uniqueness_under_condition ht' max_bounded hf'
  subst h_place_height_2
  refine ⟨f', (injection_card_bound ht hδ.1 (hk δ hδ)).trans ?_⟩
  exact_mod_cast (Nat.pow_le_pow_left h_delta_bound_15 _).trans hXY
