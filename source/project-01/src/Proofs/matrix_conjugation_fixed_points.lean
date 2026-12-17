import Proofs.galois_action_dual_pair

set_option autoImplicit false
noncomputable section
namespace complex_torus_lattice.P.matrix_conjugation_fixed_points
open abelian_variety_computability CategoryTheory MonObj Matrix

variable {α : Type} [Fintype α] [DecidableEq α]

def conjugate_clm (v : GL α ℤ) (a : Matrix α α ℤ) : Matrix α α ℤ := v.1 * a * v⁻¹.1

theorem conjugate_inverse_left (v : GL α ℤ) (a : Matrix α α ℤ) : v⁻¹.1 * conjugate_clm v a * v.1 = a := by
  simp only [conjugate_clm, Matrix.mul_assoc, Units.inv_mul, Units.inv_mul_cancel_left, Matrix.mul_one]

theorem conjugate_inverse_right (v : GL α ℤ) (a : Matrix α α ℤ) : conjugate_clm v (v⁻¹.1 * a * v.1) = a := by
  simp only [conjugate_clm, Matrix.mul_assoc, Units.mul_inv, Units.mul_inv_cancel_left, Matrix.mul_one]

theorem conjugate_mul_matrix_conjugation_fixed_points (v : GL α ℤ) (a b : Matrix α α ℤ) : conjugate_clm v (a * b) = conjugate_clm v a * conjugate_clm v b := by
  simp only [conjugate_clm, Matrix.mul_assoc, Units.inv_mul_cancel_left]

theorem conjugate_add_matrix_conjugation_fixed_points (v : GL α ℤ) (a b : Matrix α α ℤ) : conjugate_clm v (a + b) = conjugate_clm v a + conjugate_clm v b := by
  simp only [conjugate_clm, Matrix.mul_add, Matrix.add_mul]

theorem indicator_map {a b : Matrix α α ℤ} (h : ∀ n : ℕ+, ∀ p : α → ZMod n, integer_matrix_cocycle (ZMod n) a *ᵥ p = integer_matrix_cocycle (ZMod n) b *ᵥ p) :
    a = b := by
  ext x y
  let n : ℕ+ := ⟨(b x y - a x y).natAbs + 1, Nat.succ_pos _⟩
  have h2 := congrFun (h n (Pi.single y 1)) x
  simp only [mulVec_single_one, integer_matrix_cocycle, col_apply, map_apply] at h2
  have h3 := (ZMod.intCast_eq_intCast_iff_dvd_sub (a x y) (b x y) (n : ℕ)).1 h2
  have h4 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h3 (by
    rw [Int.natAbs_natCast]; exact Nat.lt_succ_self _)
  omega

variable {F : Type} [Field F] {i : F →+* algebraic_closure_Q_abelian_variety_classification} {G : matrix_minor F} {t : character_type α (torus_embedding_data i G)}

theorem floor_div_unique (ht : exact_character_property t) {f : G ⟶ G} {a b : Matrix α α ℤ} (ha : matrix_weighted_bound_property t t f a) (hb : matrix_weighted_bound_property t t f b) :
    a = b :=
  indicator_map fun n p => Multiplicative.ofAdd.injective ((ht n).1 ((ha n p).symm.trans (hb n p)))

theorem comp {f f' : G ⟶ G} {a b : Matrix α α ℤ} (ha : matrix_weighted_bound_property t t f a) (hb : matrix_weighted_bound_property t t f' b) :
    matrix_weighted_bound_property t t (f ≫ f') (b * a) := by
  intro n p
  have e : (f ≫ f').hom.hom = f.hom.hom ≫ f'.hom.hom := rfl
  rw [e, ← Category.assoc, ha n p, hb n, int_matrix_cast_mul, ← mulVec_mulVec]

theorem add {f f' f'' : G ⟶ G} {a b : Matrix α α ℤ} (ha : matrix_weighted_bound_property t t f a) (hb : matrix_weighted_bound_property t t f' b)
    (h : f''.hom.hom = f.hom.hom * f'.hom.hom) : matrix_weighted_bound_property t t f'' (a + b) := by
  intro n p
  rw [h, MonObj.comp_mul, ha n p, hb n p, ← map_mul (t n), int_matrix_cast_add, add_mulVec, ofAdd_add]

end complex_torus_lattice.P.matrix_conjugation_fixed_points

open complex_torus_lattice.P.matrix_conjugation_fixed_points in
theorem complex_torus_lattice.P.tendsto_coe_completion : complex_torus_lattice.dual_implies_ring_property := by
  intro F α _ _ _ i G t U v O ht D hO
  have centralizer_adjoin_approx : ∀ a : O, ∃ f, matrix_weighted_bound_property t t f (conjugate_clm v a) := fun a => D.mor _ ((hO a).1 a.2)
  let φ : O → (G ⟶ G) := fun a => (centralizer_adjoin_approx a).choose
  have hφ : ∀ a : O, matrix_weighted_bound_property t t (φ a) (conjugate_clm v a) := fun a => (centralizer_adjoin_approx a).choose_spec
  have inj : Function.Injective φ := by
    intro a b h
    have h1 : conjugate_clm v a = conjugate_clm v b := floor_div_unique ht (hφ a) (by rw [h]; exact hφ b)
    apply Subtype.ext
    rw [← conjugate_inverse_left v a, h1, conjugate_inverse_left]
  have surj : Function.Surjective φ := by
    intro f
    obtain ⟨a, ha, hf, -⟩ := D.mat f
    have hm : v⁻¹.1 * a * v.1 ∈ O := (hO _).2 (by
      show conjugate_clm v (v⁻¹.1 * a * v.1) ∈ U
      rw [conjugate_inverse_right]; exact ha)
    refine ⟨⟨v⁻¹.1 * a * v.1, hm⟩, ?_⟩
    have h2 := hφ ⟨v⁻¹.1 * a * v.1, hm⟩
    rw [show conjugate_clm v ((⟨v⁻¹.1 * a * v.1, hm⟩ : O) : Matrix α α ℤ) = a from conjugate_inverse_right v a] at h2
    exact D.ext _ _ a h2 hf
  let e := Equiv.ofBijective φ ⟨inj, surj⟩
  have he : ∀ x, e x = φ x := fun _ => rfl
  refine ⟨e, fun a b => ⟨?_, ?_⟩⟩
  · rw [he, he, he]
    apply D.ext _ _ (conjugate_clm v ((a * b : O) : Matrix α α ℤ)) (hφ _)
    rw [Subring.coe_mul, conjugate_mul_matrix_conjugation_fixed_points]
    exact comp (hφ b) (hφ a)
  · rw [he, he, he]
    obtain ⟨f'', hf''⟩ := D.add (φ a) (φ b)
    have h5 : φ (a + b) = f'' := D.ext _ _ _ (hφ (a + b)) (by
      rw [Subring.coe_add, conjugate_add_matrix_conjugation_fixed_points]; exact add (hφ a) (hφ b) hf'')
    rw [h5, hf'']
