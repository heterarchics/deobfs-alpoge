import Proofs.transfer_structure_congruence
import Proofs.rational_span_characterization
import Proofs.bounded_lattice_approximation
import Proofs.matrix_diophantine_approximation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence.integral_lift_result
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic
open almost_complex_lattice_automorphic.bounded_lattice_approximation (embedding_mul_vec)
open bilinear_form_shift_operator (map_int_to_rat)
variable {n : ℕ} {U V W : nat_le_mul_class n} {X Y : ℕ}

theorem polynomial_nat_bounded_by_power (p : Polynomial ℕ) : ∃ c, ∀ x, p.eval x ≤ (x + 2) ^ c := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a + b + 1, fun x => ?_⟩
    have := (ha x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
    have := (hb x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
    rw [Polynomial.eval_add, pow_succ, mul_add]
    omega
  | monomial k a =>
    refine ⟨a + k, fun x => ?_⟩
    rw [Polynomial.eval_monomial, pow_add]
    exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (Nat.pow_le_pow_left (by omega) k)

theorem mono (h : bounded_rational_submodule U X) (l : X ≤ Y) : bounded_rational_submodule U Y := le_trans h (Submodule.span_mono
  fun _ ⟨m, a, e, b⟩ => ⟨m, a, e, fun i => (b i).trans (Int.ofNat_le.2 l)⟩)
theorem height_sup_le_bounded_arithmetic_instances_3 (h : bounded_rational_submodule U X) (k : bounded_rational_submodule V X) : bounded_rational_submodule (U ⊔ V) X :=
  sup_le (le_trans h (Submodule.span_mono fun _ m => ⟨Submodule.mem_sup_left m.1, m.2⟩))
    (le_trans k (Submodule.span_mono fun _ m => ⟨Submodule.mem_sup_right m.1, m.2⟩))
theorem lift_equiv (h : bounded_rational_submodule U X) (k : ∀ a, cast_vec_int_to_rat a ∈ U → (∀ i, |a i| ≤ X) → cast_vec_int_to_rat a ∈ W) : U ≤ W :=
  le_trans h (Submodule.span_le.2 (by rintro _ ⟨m, a, rfl, b⟩; exact k a m b))
theorem extract_witness_from_existential_bounded_field_degree_framework {f g : Fin n → ℤ} {a b : ℕ} (hf : ∀ i, |f i| ≤ a) (hg : ∀ i, |g i| ≤ b) : |∑ i, f i * g i| ≤ (n * (a * b) : ℕ) := by
  have := bilinear_form_shift_operator.Z.dot_product_integer_bound (f := f) (g := g) (a := a) (b := b) (fun i => by exact_mod_cast hf i) fun i => by exact_mod_cast hg i
  rw [Fintype.card_fin] at this
  exact_mod_cast this

def involutive_structure (U : nat_le_mul_class n) (X : ℕ) : Prop := ∃ S : Set (vec_2 n ℤ), (∀ s ∈ S, ∀ i, |s i| ≤ X) ∧ ∀ x, x ∈ U ↔ ∀ s ∈ S, x ⬝ᵥ cast_vec_int_to_rat s = 0
theorem equiv_extension_pointwise_iff (n : ℕ) : ∃ c, ∀ (W : nat_le_mul_class n) X, involutive_structure W X → bounded_rational_submodule W ((X + 2) ^ c) := by
  obtain ⟨c, H⟩ := bilinear_form_shift_operator.Z.integer_matrix_one (Fin n)
  refine ⟨c, fun W X ⟨S, b, e⟩ x hx => ?_⟩
  have t : ∀ (A : sq_matrix n ℚ) s, (A * diagonal s).trace = A.diag ⬝ᵥ s := fun A s => by simp [trace, dotProduct]
  have := (H (Submodule.span ℚ ((fun s => diagonal (cast_vec_int_to_rat s)) '' S)) X X.cast_nonneg (Submodule.span_mono (by
    rintro _ ⟨s, m, rfl⟩
    refine ⟨Submodule.subset_span ⟨s, m, rfl⟩, diagonal s, (diagonal_map Int.cast_zero).symm, fun i j => ?_⟩
    rw [diagonal_apply]
    split_ifs
    · exact_mod_cast b s m i
    · simp))).1 (show diagonal x ∈ bilinear_form_shift_operator.ad_injective_via_dot_product _ from fun _ => bilinear_form_shift_operator.Z.trace_zero_on_span (by
      rintro _ ⟨s, m, rfl⟩
      rw [t, diag_diagonal]
      exact (e x).1 hx s m))
  rw [← diag_diagonal x]
  refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap (diagLinearMap _ ℚ ℚ) _)).2 ?_ this)
  rintro _ ⟨m, z, rfl, b'⟩
  exact Submodule.subset_span ⟨(e _).2 fun s k => (t (map_int_to_rat z) (cast_vec_int_to_rat s)).symm.trans (m _ (Submodule.subset_span ⟨s, k, rfl⟩)), z.diag, rfl,
    fun i => by exact_mod_cast b' i i⟩
def dot_product (x : vec_2 n ℚ) : nat_le_mul_class n := LinearMap.ker (dotProductBilin ℚ ℚ x)
theorem predicate_monotone_in_radius_v2 (n : ℕ) : ∃ c, ∀ (V : nat_le_mul_class n) X, bounded_rational_submodule V X → involutive_structure V ((X + 2) ^ c) := by
  obtain ⟨c, H⟩ := equiv_extension_pointwise_iff n
  refine ⟨c, fun V X h => ?_⟩
  have m : ∀ w, w ∈ ⨅ x ∈ V, dot_product x ↔ ∀ x ∈ V, x ⬝ᵥ w = 0 := fun w => by simp only [Submodule.mem_iInf]; rfl
  have := H _ X ⟨{a | cast_vec_int_to_rat a ∈ V ∧ ∀ i, |a i| ≤ X}, fun _ => And.right, fun w => (m w).trans
    ⟨fun k s q => (dotProduct_comm _ _).trans (k _ q.1), fun k x q => (dotProduct_comm _ _).trans
      (lift_equiv (W := dot_product w) h (fun a p b => k a ⟨p, b⟩) q)⟩⟩
  refine ⟨{a | (cast_vec_int_to_rat a ∈ ⨅ x ∈ V, dot_product x) ∧ ∀ i, |a i| ≤ ((X + 2) ^ c : ℕ)}, fun _ => And.right,
    fun x => ⟨fun q s k => (m _).1 k.1 x q, fun k => by_contra fun q => ?_⟩⟩
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem q inferInstance
  have e : ∀ y, y ⬝ᵥ (fun i => f fun j => if i = j then 1 else 0) = f y := fun y => (f.pi_apply_eq_sum_univ y).symm
  exact f1 ((e x).symm.trans (lift_equiv (W := dot_product x) this (fun a p b => k a ⟨p, b⟩)
    ((m _).2 fun y q => (e y).trans (f2.le (Submodule.mem_map_of_mem q)))))

variable {D : data_bundle_almost_complex_lattice_automorphic}
theorem adjoint_commutes_with_coe (a : vec_2 D.n ℤ) : ad D.L ℚ (cast_vec_int_to_rat a) = map_int_to_rat (ad D.L ℤ a) := by
  ext p q
  simp only [ad, cast_vec_int_to_rat, map_int_to_rat, Matrix.sum_apply, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_id]
theorem mem_annihilator_iff_mul_vec {U V : nat_le_mul_class D.n} {z : vec_2 D.n ℚ} : z ∈ commutator_set D U V ↔ ∀ x ∈ U, ad D.L ℚ x *ᵥ z ∈ V := by
  simp only [commutator_set, Submodule.mem_iInf]; rfl
theorem adjoint_entry_bound (D : data_bundle_almost_complex_lattice_automorphic) : ∃ C : ℕ, ∀ (a : vec_2 D.n ℤ) (X : ℕ), (∀ i, |a i| ≤ X) → ∀ i j, |ad D.L ℤ a i j| ≤ (D.n * (X * C) : ℕ) := by
  obtain ⟨C, h⟩ := Finite.exists_le fun p : Fin D.n × Fin D.n × Fin D.n => (D.L.c p.1 p.2.1 p.2.2).natAbs
  refine ⟨C, fun a X b i j => ?_⟩
  rw [ad, Matrix.sum_apply]
  exact extract_witness_from_existential_bounded_field_degree_framework b fun l => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (h (l, i, j)))

theorem den (D : data_bundle_almost_complex_lattice_automorphic) : ∃ C c : ℕ, ∀ U X y, bounded_rational_submodule U X → D.compatible_tau_lie U y →
    ∃ N ≤ (D.n * (X * C) + 2) ^ c * (transpose_relation D.L ℤ).det.natAbs ^ 2, D.valuation_divisibility_property_bounded_integer_matrix_constructions U N := by
  obtain ⟨C, hC⟩ := adjoint_entry_bound D
  obtain ⟨c, H⟩ := bilinear_form_shift_operator.Z.integer_matrix_one (Fin D.n)
  refine ⟨C, c, fun U X y h o => ?_⟩
  obtain ⟨N, ⟨triangular_action_conditions, d⟩, b⟩ := (H (U.map (ad_linear_map_simultaneous_diagonalization_lie D.L ℚ)) (D.n * (X * C) : ℕ) (Nat.cast_nonneg _) (Submodule.map_le_iff_le_comap.2
    (lift_equiv h fun a m b => Submodule.subset_span ⟨⟨_, m, rfl⟩, _, adjoint_commutes_with_coe a, fun i j => by exact_mod_cast hC a X b i j⟩))).2 (by
      rintro _ ⟨w, m, rfl⟩ k
      rw [bounded_lattice_approximation.lie_module_property o m fun a q => (ad_trace_bilinear_form _ _).trans (k _ ⟨a, q, rfl⟩), map_zero])
  have kappa_injective : ((transpose_relation D.L ℤ).det : ℚ) ≠ 0 := (Int.cast_det _).trans_ne (M_nonsingular (R := ℚ) D.mem)
  refine ⟨N * _, Nat.mul_le_mul_right _ (by exact_mod_cast b),
    mul_pos triangular_action_conditions (pow_pos (Int.natAbs_pos.2 (Int.cast_ne_zero.1 kappa_injective)) 2), fun a => ?_⟩
  obtain ⟨B, ⟨w, m, e⟩, k⟩ := d (ad D.L ℤ a)
  have e1 : cast_vec_int_to_rat (fun i => (ad D.L ℤ (Pi.single i 1) * B).trace) = map_int_to_rat (transpose_relation D.L ℤ) *ᵥ w := funext fun i => by
    have := ad_trace_bilinear_form (L := D.L) (cast_vec_int_to_rat (Pi.single i 1)) w
    rw [adjoint_commutes_with_coe, ad_eq_linear_map w, e, bilinear_form_shift_operator.Z.trace_int_cast_mul_commutes, show cast_vec_int_to_rat (Pi.single i 1) = Pi.single i 1 from funext fun j => by
      simp [cast_vec_int_to_rat, Pi.single_apply], single_one_dotProduct] at this
    exact this.symm
  have e2 : cast_vec_int_to_rat (((transpose_relation D.L ℤ).det • (transpose_relation D.L ℤ).adjugate) *ᵥ fun i => (ad D.L ℤ (Pi.single i 1) * B).trace) =
      ((transpose_relation D.L ℤ).det : ℚ) ^ 2 • w := by
    have := congrArg (Int.castRingHom ℚ).mapMatrix (smul_mul_assoc (transpose_relation D.L ℤ).det (transpose_relation D.L ℤ).adjugate (transpose_relation D.L ℤ))
    rw [adjugate_mul, map_mul, map_zsmul _ _ (_ • 1), map_zsmul _ _ 1, map_one] at this
    rw [embedding_mul_vec, e1, mulVec_mulVec]
    refine (congrArg (· *ᵥ w) this).trans ?_
    simp only [smul_mulVec, one_mulVec, pow_two, mul_smul, Int.cast_smul_eq_zsmul]
  refine ⟨_, e2 ▸ U.smul_mem _ m, fun x q => ?_⟩
  have := k _ ⟨x, q, rfl⟩
  rw [← adjoint_commutes_with_coe, ← e, ad_eq_linear_map, ← map_smul, ← map_sub, ← ad_eq_linear_map, ← ad_eq_linear_map, ← ad_trace_bilinear_form] at this
  rw [e2, Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, mul_comm, mul_smul, ← smul_sub, smul_dotProduct,
    this, smul_zero]

open Polynomial in
theorem submatrix_2 : Ab_condition_def := fun D => by
  obtain ⟨a, ha⟩ := equiv_extension_pointwise_iff D.n
  obtain ⟨b, hb⟩ := predicate_monotone_in_radius_v2 D.n
  obtain ⟨e, he⟩ := adjoint_entry_bound D
  obtain ⟨f, g, hd⟩ := den D
  obtain ⟨c, H⟩ := polynomial_nat_bounded_by_power ((C D.n * (Polynomial.X * C f) + 2) ^ g * C ((transpose_relation D.L ℤ).det.natAbs ^ 2) + ((Polynomial.X + 2) ^ b + 2) ^ a +
    (C D.n * ((Polynomial.X + 2) ^ b * (C D.n * (Polynomial.X * C e))) + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at H
  refine ⟨c, fun U X h => ⟨fun y o => (hd U X y h o).imp fun N k => ⟨by have := H X; omega, k.2⟩, fun V h' => ?_⟩⟩
  obtain ⟨S, s1, s2⟩ := hb U X h
  obtain ⟨T, t1, t2⟩ := hb V X h'
  refine ⟨mono (ha _ ((X + 2) ^ b) ⟨S ∪ T, fun s m => m.elim (s1 s) (t1 s), fun x => ?_⟩) (by have := H X; omega),
    mono (ha _ (D.n * ((X + 2) ^ b * (D.n * (X * e)))) ⟨Set.image2 (fun s a => s ᵥ* ad D.L ℤ a) T
      {a | cast_vec_int_to_rat a ∈ U ∧ ∀ i, |a i| ≤ X}, ?_, fun z => ?_⟩) (by have := H X; omega)⟩
  · rw [Submodule.mem_inf, s2, t2, Set.forall_mem_union]
  · rintro _ ⟨s, m, a, q, rfl⟩ i
    exact extract_witness_from_existential_bounded_field_degree_framework (t1 s m) fun l => he a X q.2 l i
  · have : ∀ s a, z ⬝ᵥ cast_vec_int_to_rat (s ᵥ* ad D.L ℤ a) = (ad D.L ℚ (cast_vec_int_to_rat a) *ᵥ z) ⬝ᵥ cast_vec_int_to_rat s := fun s a => by
      rw [← mulVec_transpose, embedding_mul_vec, dotProduct_mulVec, ← mulVec_transpose, adjoint_commutes_with_coe]
      rfl
    simp only [mem_annihilator_iff_mul_vec, Set.forall_mem_image2, this]
    refine ⟨fun k s m a q => (t2 _).1 (k _ q.1) s m, fun k x q => ?_⟩
    rw [ad_antisymmetric_simultaneous_diagonalization_lie]
    exact neg_mem (lift_equiv (W := V.comap (ad D.L ℚ z).mulVecLin) h (fun a p r => by
      rw [Submodule.mem_comap, mulVecLin_apply, ad_antisymmetric_simultaneous_diagonalization_lie]; exact neg_mem ((t2 _).2 fun s m => k s m a ⟨p, r⟩)) q)

end almost_complex_lattice_automorphic.transfer_structure_congruence.integral_lift_result
