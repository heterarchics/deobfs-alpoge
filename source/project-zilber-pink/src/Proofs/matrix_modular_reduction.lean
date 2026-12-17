import Proofs.galois_integral_extension
import Proofs.integral_matrix_automorphism
import Proofs.rational_span_characterization

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism
open Matrix almost_complex_lattice_automorphic.matrix_degree_bounded
open L (parabolic_automorphism_structure M_nonsingular)
namespace span_of_bilinear_pair
variable {D : data_bundle_almost_complex_lattice_automorphic} {d M n : ℕ} {α β : sq_matrix D.n ℚ}
theorem mod_four_characterization {A B : sq_matrix n ℤ} : congruent_mod_n M A B ↔ ∃ X : sq_matrix n ℤ, A = B + (M : ℤ) • X :=
  ⟨fun h => by
    choose X e using h
    exact ⟨of X, Matrix.ext fun i j => sub_eq_iff_eq_add'.1 (e i j)⟩, fun ⟨X, e⟩ i j => ⟨X i j, sub_eq_iff_eq_add'.2 (congrFun₂ e i j)⟩⟩
theorem scales_with_integer_scalar (e : ℕ) (A : sq_matrix n ℤ) : map_int_to_rat ((e : ℤ) • A) = (e : ℚ) • map_int_to_rat A :=
  Matrix.ext fun _ _ => (Int.cast_mul _ _).trans (congrArg (· * _) (Int.cast_natCast e))
theorem map_add_compat (A B : sq_matrix n ℤ) : map_int_to_rat (A + B) = map_int_to_rat A + map_int_to_rat B := Matrix.ext fun _ _ => Int.cast_add _ _
theorem lift_factorization_existence {e : ℕ} (p : 0 < e) {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V] {a b : V}
    (h : (e : K) • a = (e : K) • b) : a = b := smul_right_injective _ (Nat.cast_ne_zero.2 p.ne' : (e : K) ≠ 0) h
theorem lift_to_set_member (h : multiplier_structure D D d α) {A : sq_matrix D.n ℤ} (e : map_int_to_rat A = α) (c : congruent_mod_n M A 1) : ∃ γ ∈ D.tag_of M, γ.1 = A := by
  have k := congrArg det (parabolic_automorphism_structure.transpose_relation (L := D.L) h.2.1.1 (right_inv_2 h))
  rw [det_mul, det_mul, det_transpose, ← e, show (map_int_to_rat A).det = (A.det : ℚ) from (Int.cast_det A).symm] at k
  have u : IsUnit A.det := isUnit_iff_exists_inv.2 ⟨A.det, by
    exact_mod_cast mul_right_cancel₀ (M_nonsingular (R := ℚ) D.mem)
      (show (A.det : ℚ) * A.det * (transpose_relation D.L ℚ).det = 1 * (transpose_relation D.L ℚ).det by linear_combination k)⟩
  obtain ⟨γ, a, rfl⟩ := unit_norm_lift h e (B := A⁻¹) (inv_eq_right_inv (by rw [← e, ← mul_integral_extension_automorphism_2, mul_nonsing_inv _ u, norm_one_integral_extension_automorphism])).symm
  exact ⟨γ, mem_set_iff_norm_and_coprime.2 ⟨a, c⟩, rfl⟩
theorem ratio_in_torus (h' : multiplier_structure D D d β) {A B W : sq_matrix D.n ℤ} (a : map_int_to_rat A = (d : ℚ) • α) (b : map_int_to_rat B = (d : ℚ) • β) (c : congruent_mod_n (M * d ^ 2) A (W * B)) :
    ∃ G, map_int_to_rat G = α * β⁻¹ ∧ congruent_mod_n M G W := by
  obtain ⟨B', b'⟩ := (iff_integral_extension_automorphism.1 h').2.2.2.2.2
  obtain ⟨X, e⟩ := mod_four_characterization.1 c
  refine ⟨W + (M : ℤ) • (X * B'), lift_factorization_existence (K := ℚ) h'.1 ?_, mod_four_characterization.2 ⟨_, rfl⟩⟩
  rw [← smul_mul_assoc (d : ℚ) α, ← a, e, map_add_compat, map_add_compat, scales_with_integer_scalar, scales_with_integer_scalar, mul_integral_extension_automorphism_2, mul_integral_extension_automorphism_2, b, b', add_mul, mul_assoc]
  simp only [smul_add, mul_smul_comm, smul_mul_assoc, smul_smul, right_inv_2 h', mul_one]
  congr 2
  push_cast
  ring
theorem lift_map_ring_equiv_compat (h : multiplier_structure D D d α) : D.matroid_isomorphism D α :=
  ⟨(rank_of_isUnit α (isUnit_iff_exists.2 ⟨_, right_inv_2 h, left_inv_2 h⟩)).trans (Fintype.card_fin _), rfl, h.2.1⟩
end span_of_bilinear_pair
open span_of_bilinear_pair
theorem diophantine_approximation_property_holds_integral_extension_automorphism : diophantine_approximation_property_integral_extension_automorphism := fun D => by
  refine ⟨fun M γ m => ⟨unit_for m, (mem_set_iff_norm_and_coprime.1 m).2, hom_group_action_equiv γ, fun M' c => mem_set_iff_norm_and_coprime.2 ⟨(mem_set_iff_norm_and_coprime.1 m).1, c⟩⟩, fun d α h =>
    ⟨isUnit_iff_exists.2 ⟨_, right_inv_2 h, left_inv_2 h⟩, inv_integral_extension_automorphism h, fun _ _ => mul_integral_extension_automorphism_3 h, fun _ _ => exists_conjugating_element_integral_extension_automorphism h⟩, fun d M l => ?_,
    fun d α h a b => ext_iff_mulVec.2 fun x => sub_eq_zero.1 (by_contra fun z => ?_)⟩
  · obtain rfl | p := d.eq_zero_or_pos
    · exact ⟨∅, fun α h => h.1.false.elim⟩
    have : NeZero (M * d ^ 2) := ⟨(mul_pos l.1 (pow_pos p 2)).ne'⟩
    let z : sq_matrix D.n ℚ → sq_matrix D.n ℤ := fun α => of fun i j => (d * α i j).num
    let f : sq_matrix D.n ℚ → sq_matrix D.n (ZMod (M * d ^ 2)) := fun α => (z α).map Int.cast
    have k : ∀ α, multiplier_structure D D d α → map_int_to_rat (z α) = (d : ℚ) • α := fun α h => Matrix.ext fun i j =>
      Rat.coe_int_num_of_den_eq_one (h.2.2.choose_spec.2.2.2 i j).1
    refine ⟨(Set.finite_range (Function.invFunOn f {α | multiplier_structure D D d α})).toFinset, fun α h =>
      ⟨_, (Set.Finite.mem_toFinset _).2 ⟨f α, rfl⟩, ?_⟩⟩
    have h' : multiplier_structure D D d _ := Function.invFunOn_apply_mem (f := f) (s := {α | multiplier_structure D D d α}) h
    have e := Function.invFunOn_apply_eq (f := f) (s := {α | multiplier_structure D D d α}) h
    obtain ⟨G, g, c⟩ := ratio_in_torus (M := M) (W := 1) h' (k _ h) (k _ h') fun i j => by
      rw [one_mul]
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ e i j)
    obtain ⟨γ, m, rfl⟩ := lift_to_set_member (mul_integral_extension_automorphism_3 h (inv_integral_extension_automorphism h')) g c
    exact ⟨γ, m, by rw [g, mul_assoc, left_inv_2 h', mul_one]⟩
  · rw [← sub_mulVec] at z
    have e : ((α - 1) *ᵥ x) ⬝ᵥ transpose_relation D.L ℚ *ᵥ (α - 1) *ᵥ x = 0 := by
      have k := b _ (a x)
      generalize hc : (α - 1) *ᵥ x = c at k
      conv_lhs => enter [1]; rw [← hc]
      rw [sub_mulVec, one_mulVec, sub_dotProduct, sub_eq_zero]
      conv_lhs => rw [← k, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
        parabolic_automorphism_structure.transpose_relation (L := D.L) h.2.1.1 (right_inv_2 h)]
    have y := a x D.y₀ (mem_connectedComponentIn D.mem)
    generalize (α - 1) *ᵥ x = c at z e y
    have p := D.mem.2.dotProduct_mulVec_pos (x := int_to_rat_coe c) fun q => z (funext fun i => Rat.cast_eq_zero.1 (congrFun q i))
    rw [neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, show ad D.L ℝ D.y₀ *ᵥ int_to_rat_coe c = 0 from y,
      mulVec_zero, smul_zero, add_zero, dotProduct_neg, star_trivial, show int_to_rat_coe c ⬝ᵥ transpose_relation D.L ℝ *ᵥ int_to_rat_coe c =
        ((c ⬝ᵥ transpose_relation D.L ℚ *ᵥ c : ℚ) : ℝ) by simp [transpose_relation, int_to_rat_coe, mulVec, dotProduct], e] at p
    simp at p
end almost_complex_lattice_automorphic.integral_extension_automorphism
