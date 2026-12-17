import Proofs.transfer_structure_congruence
import Proofs.scalar_mul_congruence
import Proofs.int_rat_matrix_embedding_2

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence
open Matrix Module almost_complex_lattice_automorphic.L
variable {n m k N : ℕ}

open TensorProduct in
theorem unit_avoidance_subset (B : Type) [CommRing B] : ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℚ A) (f : B →+* A),
    ∀ b, f b = 0 ↔ ∃ d : ℤ, d ≠ 0 ∧ d • b = 0 :=
  ⟨ℚ ⊗[ℤ] B, inferInstance, inferInstance, (Algebra.TensorProduct.includeRight : B →ₐ[ℤ] ℚ ⊗[ℤ] B).toRingHom, fun _ =>
    (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ B 1)).trans
      ⟨fun ⟨s, h⟩ => ⟨s, nonZeroDivisors.coe_ne_zero s, h⟩, fun ⟨d, a, h⟩ => ⟨⟨d, mem_nonZeroDivisors_of_ne_zero a⟩, h⟩⟩⟩
structure admissible_ring_structure where
  A : Type
  [r : CommRing A]
  [a : Algebra ℚ A]
  h : (ℕ → ℤ) →+* A
  z : ∀ x, h x = 0 ↔ ∃ d : ℤ, d ≠ 0 ∧ ∀ N : ℕ, 0 < N → (N : ℤ) ∣ d * x N
theorem admissible_ring_exists : Nonempty admissible_ring_structure := by
  obtain ⟨A, _, _, f, h⟩ := unit_avoidance_subset (∀ N : ℕ+, ZMod N)
  refine ⟨⟨A, f.comp (Pi.ringHom fun N : ℕ+ => (Int.castRingHom (ZMod N)).comp (Pi.evalRingHom (fun _ : ℕ => ℤ) N)), fun x =>
    (h _).trans (exists_congr fun d => and_congr_right fun _ => ?_)⟩⟩
  have e : ∀ N : ℕ, d • (x N : ZMod N) = 0 ↔ (N : ℤ) ∣ d * x N := fun N => by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul, zsmul_eq_mul]
  exact ⟨fun a N p => (e N).1 (congrFun a ⟨N, p⟩), fun a => funext fun N => (e N).2 (a N N.2)⟩
def local_data_structure_p_adic_valuation_galois_2 : Type := admissible_ring_exists.some.A
instance : CommRing local_data_structure_p_adic_valuation_galois_2 := admissible_ring_exists.some.r
instance : Algebra ℚ local_data_structure_p_adic_valuation_galois_2 := admissible_ring_exists.some.a
def hat : (ℕ → ℤ) →+* local_data_structure_p_adic_valuation_galois_2 := admissible_ring_exists.some.h
theorem integer_matrix_one (x : ℕ → ℤ) (h : ∀ N : ℕ, 0 < N → (N : ℤ) ∣ x N) : hat x = 0 :=
  (admissible_ring_exists.some.z x).2 ⟨1, one_ne_zero, fun N p => (h N p).mul_left 1⟩
theorem total_scale (x : ℕ → ℤ) (c : ∀ N N' : ℕ, 0 < N' → N ∣ N' → (N : ℤ) ∣ x N - x N') (h : hat x = 0) (N : ℕ) (p : 0 < N) :
    (N : ℤ) ∣ x N := by
  obtain ⟨d, a, h⟩ := (admissible_ring_exists.some.z x).1 h
  have q := Nat.mul_pos (Int.natAbs_pos.2 a) p
  have e : d * N ∣ ((d.natAbs * N : ℕ) : ℤ) := by rw [Nat.cast_mul]; exact mul_dvd_mul_right (Int.dvd_natAbs.2 dvd_rfl) _
  simpa using dvd_add (c N _ q (Dvd.intro_left _ rfl)) ((mul_dvd_mul_iff_left a).1 (e.trans (h _ q)))
instance : Nontrivial local_data_structure_p_adic_valuation_galois_2 := ⟨1, 0, fun h =>
  absurd (show (2 : ℤ) ∣ 1 from total_scale 1 (fun _ _ _ _ => by simp) ((map_one hat).trans h) 2 two_pos) (by decide)⟩
theorem hat_const_seq_eq_algebra_map (a : ℤ) : hat (fun _ => a) = algebraMap ℚ local_data_structure_p_adic_valuation_galois_2 a := (map_intCast hat a).trans (map_intCast _ a).symm

abbrev algebraic_structure_data_centralizer_adjoin_approximation (m n : ℕ) (R : Type) := Matrix (Fin m) (Fin n) R
abbrev map_int_to_rat (A : algebraic_structure_data_centralizer_adjoin_approximation m n ℤ) : algebraic_structure_data_centralizer_adjoin_approximation m n ℚ := A.map (Int.cast : ℤ → ℚ)
section
variable {A B C : algebraic_structure_data_centralizer_adjoin_approximation m n ℤ}
theorem congruent_mod_N_iff_map_zmod : congruent_mod_n N A B ↔ A.map (Int.castRingHom (ZMod N)) = B.map (Int.castRingHom (ZMod N)) :=
  (forall₂_congr fun i j => by
    rw [Matrix.sub_apply, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]; rfl).trans Matrix.ext_iff
theorem congruent_mod_N_refl : congruent_mod_n N A A := congruent_mod_N_iff_map_zmod.2 rfl
theorem relation_M_symmetric (h : congruent_mod_n N A B) : congruent_mod_n N B A := congruent_mod_N_iff_map_zmod.2 (congruent_mod_N_iff_map_zmod.1 h).symm
theorem relation_M_transitive (h : congruent_mod_n N A B) (h' : congruent_mod_n N B C) : congruent_mod_n N A C := congruent_mod_N_iff_map_zmod.2 ((congruent_mod_N_iff_map_zmod.1 h).trans (congruent_mod_N_iff_map_zmod.1 h'))
theorem approx_cong_mul {A' B' : algebraic_structure_data_centralizer_adjoin_approximation n k ℤ} (h : congruent_mod_n N A B) (h' : congruent_mod_n N A' B') : congruent_mod_n N (A * A') (B * B') := congruent_mod_N_iff_map_zmod.2 (by
  rw [Matrix.map_mul, Matrix.map_mul, congruent_mod_N_iff_map_zmod.1 h, congruent_mod_N_iff_map_zmod.1 h'])
theorem approx_cong_of_dvd {N' : ℕ} (d : N ∣ N') (h : congruent_mod_n N' A B) : congruent_mod_n N A B := fun i j => (Int.natCast_dvd_natCast.2 d).trans (h i j)
theorem approx_cong_vec_mul (h : congruent_mod_n N A B) (a : vec_2 n ℤ) (i : Fin m) : (N : ℤ) ∣ (A *ᵥ a - B *ᵥ a) i := by
  rw [← sub_mulVec, mulVec, dotProduct]; exact Finset.dvd_sum fun j _ => (h i j).mul_right _
end
def approx_sequence (u : ℕ → algebraic_structure_data_centralizer_adjoin_approximation m n ℤ) : Prop := ∀ N N', 0 < N' → N ∣ N' → congruent_mod_n N (u N) (u N')
def ad_mul_vec_swap_right (u : ℕ → algebraic_structure_data_centralizer_adjoin_approximation m n ℤ) : algebraic_structure_data_centralizer_adjoin_approximation m n local_data_structure_p_adic_valuation_galois_2 := (Matrix.of fun i j N => u N i j).map hat
def boolean_component_weight (x : ℕ → vec_2 n ℤ) : vec_2 n local_data_structure_p_adic_valuation_galois_2 := hat ∘ fun i N => x N i
def mod_p_map : algebraic_structure_data_centralizer_adjoin_approximation m n ℚ →ₗ[ℚ] algebraic_structure_data_centralizer_adjoin_approximation m n local_data_structure_p_adic_valuation_galois_2 := (Algebra.linearMap ℚ local_data_structure_p_adic_valuation_galois_2).mapMatrix
def semiconj_map : vec_2 n ℚ →ₗ[ℚ] vec_2 n local_data_structure_p_adic_valuation_galois_2 := (Algebra.linearMap ℚ local_data_structure_p_adic_valuation_galois_2).compLeft (Fin n)
variable {u v : ℕ → algebraic_structure_data_centralizer_adjoin_approximation m n ℤ}
theorem approx_sequence.const (A : algebraic_structure_data_centralizer_adjoin_approximation m n ℤ) : approx_sequence fun _ => A := fun _ _ _ _ => congruent_mod_N_refl
theorem approx_sequence.mul {w : ℕ → algebraic_structure_data_centralizer_adjoin_approximation n k ℤ} (a : approx_sequence u) (b : approx_sequence w) : approx_sequence fun N => u N * w N :=
  fun N N' p d => approx_cong_mul (a N N' p d) (b N N' p d)
theorem approx_sequence.sub_2 (a : approx_sequence u) (b : approx_sequence v) : approx_sequence fun N => u N - v N := fun N N' p d i j => by
  have := dvd_sub (a N N' p d i j) (b N N' p d i j)
  rwa [Matrix.sub_apply, Matrix.sub_apply, sub_sub_sub_comm] at this
theorem approx_to_adic_matrix_mul (u : ℕ → algebraic_structure_data_centralizer_adjoin_approximation m n ℤ) (w : ℕ → algebraic_structure_data_centralizer_adjoin_approximation n k ℤ) : ad_mul_vec_swap_right (fun N => u N * w N) = ad_mul_vec_swap_right u * ad_mul_vec_swap_right w := by
  rw [ad_mul_vec_swap_right, ad_mul_vec_swap_right, ad_mul_vec_swap_right, ← Matrix.map_mul]; congr 1; ext i j N; simp [mul_apply]
theorem approx_to_adic_matrix_sub (u v : ℕ → algebraic_structure_data_centralizer_adjoin_approximation m n ℤ) : ad_mul_vec_swap_right (fun N => u N - v N) = ad_mul_vec_swap_right u - ad_mul_vec_swap_right v :=
  Matrix.ext fun i j => map_sub hat (fun N => u N i j) fun N => v N i j
theorem of_real_implies_complex (A : algebraic_structure_data_centralizer_adjoin_approximation m n ℤ) : ad_mul_vec_swap_right (fun _ => A) = mod_p_map (map_int_to_rat A) := Matrix.ext fun i j => hat_const_seq_eq_algebra_map (A i j)
theorem adjoint_map_commutes (h : ∀ N, 0 < N → congruent_mod_n N (u N) (v N)) : ad_mul_vec_swap_right u = ad_mul_vec_swap_right v :=
  sub_eq_zero.1 ((approx_to_adic_matrix_sub u v).symm.trans (Matrix.ext fun i j => integer_matrix_one _ fun N p => h N p i j))
theorem zmod_matrix_equiv_iff (a : approx_sequence u) (b : approx_sequence v) : (∀ N, 0 < N → congruent_mod_n N (u N) (v N)) ↔ ad_mul_vec_swap_right u = ad_mul_vec_swap_right v :=
  ⟨adjoint_map_commutes, fun h N p i j => total_scale (fun N => (u N - v N) i j) (fun N N' p d => a.sub_2 b N N' p d i j)
    (congrFun₂ ((approx_to_adic_matrix_sub u v).trans (sub_eq_zero.2 h)) i j) N p⟩
theorem limit_of_pointwise_mul_eq_mul_limit (u : ℕ → algebraic_structure_data_centralizer_adjoin_approximation m n ℤ) (x : ℕ → vec_2 n ℤ) : boolean_component_weight (fun N => u N *ᵥ x N) = ad_mul_vec_swap_right u *ᵥ boolean_component_weight x := funext fun i => by
  refine .trans (congrArg hat ?_) (hat.map_mulVec (Matrix.of fun i j N => u N i j) (fun j N => x N j) i)
  ext N; simp [mulVec, dotProduct]
theorem limit_of_constant_seq (a : vec_2 n ℤ) : boolean_component_weight (fun _ => a) = semiconj_map (cast_vec_int_to_rat a) := funext fun i => hat_const_seq_eq_algebra_map (a i)
theorem limit_congr_mod {x y : ℕ → vec_2 n ℤ} (h : ∀ N : ℕ, 0 < N → ∀ i, (N : ℤ) ∣ (x N - y N) i) : boolean_component_weight x = boolean_component_weight y := funext fun i =>
  sub_eq_zero.1 ((map_sub hat (fun N => x N i) fun N => y N i).symm.trans (integer_matrix_one _ fun N p => h N p i))
theorem limit_mul_eq_iff (c : approx_sequence u) {a : vec_2 n ℤ} {b : vec_2 m ℤ} :
    (∀ N : ℕ, 0 < N → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - b) i) ↔ ad_mul_vec_swap_right u *ᵥ semiconj_map (cast_vec_int_to_rat a) = semiconj_map (cast_vec_int_to_rat b) := by
  rw [← limit_of_constant_seq, ← limit_of_constant_seq, ← limit_of_pointwise_mul_eq_mul_limit]
  exact ⟨limit_congr_mod, fun h N p i => total_scale (fun N => (u N *ᵥ a - b) i) (fun N N' p d => by simpa using approx_cong_vec_mul (c N N' p d) a i)
    ((map_sub hat (fun N => (u N *ᵥ a) i) fun _ => b i).trans (sub_eq_zero.2 (congrFun h i))) N p⟩
theorem embedding_zero_transfer_structure_congruence : cast_vec_int_to_rat (0 : vec_2 n ℤ) = 0 := funext fun _ => Int.cast_zero
theorem embedding_injective_transfer_structure_congruence : Function.Injective (cast_vec_int_to_rat : vec_2 n ℤ → _) := fun _ _ h => funext fun i => Int.cast_injective (congrFun h i)
theorem embedding_mul_vec (A : algebraic_structure_data_centralizer_adjoin_approximation m n ℤ) (a : vec_2 n ℤ) : cast_vec_int_to_rat (A *ᵥ a) = map_int_to_rat A *ᵥ cast_vec_int_to_rat a :=
  funext fun i => (Int.castRingHom ℚ).map_mulVec A a i
theorem limit_mul_vec_eq_zero_iff (c : approx_sequence u) {a : vec_2 n ℤ} : (∀ N : ℕ, 0 < N → ∀ i, (N : ℤ) ∣ (u N *ᵥ a) i) ↔ ad_mul_vec_swap_right u *ᵥ semiconj_map (cast_vec_int_to_rat a) = 0 := by
  have := limit_mul_eq_iff c (a := a) (b := 0)
  simpa only [sub_zero, embedding_zero_transfer_structure_congruence, map_zero] using this
theorem rat_matrix_det_mul (α : algebraic_structure_data_centralizer_adjoin_approximation m n ℚ) (β : algebraic_structure_data_centralizer_adjoin_approximation n k ℚ) : mod_p_map (α * β) = mod_p_map α * mod_p_map β := Matrix.map_mul (f := algebraMap ℚ local_data_structure_p_adic_valuation_galois_2)
theorem rat_matrix_det_one : mod_p_map (1 : sq_matrix n ℚ) = 1 := Matrix.map_one _ (map_zero (algebraMap ℚ local_data_structure_p_adic_valuation_galois_2)) (map_one (algebraMap ℚ local_data_structure_p_adic_valuation_galois_2))
theorem one_in_subgroup : ad_mul_vec_swap_right (fun _ => (1 : sq_matrix n ℤ)) = 1 := by rw [of_real_implies_complex, map_int_to_rat, Matrix.map_one _ Int.cast_zero Int.cast_one, rat_matrix_det_one]
theorem rat_matrix_mul_vec_embedding (α : algebraic_structure_data_centralizer_adjoin_approximation m n ℚ) (x : vec_2 n ℚ) : mod_p_map α *ᵥ semiconj_map x = semiconj_map (α *ᵥ x) :=
  funext fun i => ((algebraMap ℚ local_data_structure_p_adic_valuation_galois_2).map_mulVec α x i).symm
theorem embedding_rat_injective : Function.Injective (semiconj_map : vec_2 n ℚ → vec_2 n local_data_structure_p_adic_valuation_galois_2) :=
  fun _ _ h => funext fun i => (algebraMap ℚ local_data_structure_p_adic_valuation_galois_2).injective (congrFun h i)
theorem matrix_cast_injective : Function.Injective (mod_p_map : algebraic_structure_data_centralizer_adjoin_approximation m n ℚ → algebraic_structure_data_centralizer_adjoin_approximation m n local_data_structure_p_adic_valuation_galois_2) :=
  fun _ _ h => Matrix.ext fun i j => (algebraMap ℚ local_data_structure_p_adic_valuation_galois_2).injective (congrFun₂ h i j)
theorem embedding_single (j : Fin n) : semiconj_map (cast_vec_int_to_rat (Pi.single j 1)) = Pi.single j 1 := by
  ext i; by_cases h : i = j <;> simp [semiconj_map, cast_vec_int_to_rat, h]
theorem cauchy_seq_rat_is_int (x : ℕ → ℤ) (c : ∀ N N' : ℕ, 0 < N' → N ∣ N' → (N : ℤ) ∣ x N - x N') {q : ℚ} (h : hat x = algebraMap ℚ local_data_structure_p_adic_valuation_galois_2 q) :
    ∃ z : ℤ, q = z := by
  have e : hat ((fun _ => (q.den : ℤ)) * x - fun _ => q.num) = 0 := by
    rw [map_sub, map_mul, hat_const_seq_eq_algebra_map, hat_const_seq_eq_algebra_map, h, ← map_mul, Int.cast_natCast, mul_comm, Rat.mul_den_eq_num, sub_self]
  obtain ⟨z, a⟩ := total_scale _ (fun N N' p d => by simpa [mul_sub] using (c N N' p d).mul_left (q.den : ℤ)) e q.den q.den_pos
  refine ⟨x q.den - z, mul_right_cancel₀ (Nat.cast_ne_zero.2 q.den_nz) ?_⟩
  have : (q.den : ℚ) * x q.den - q.num = q.den * z := by exact_mod_cast (show (q.den : ℤ) * x q.den - q.num = q.den * z from a)
  rw [Rat.mul_den_eq_num]; push_cast; linear_combination -this
theorem integral_lift_via_coprime_denominator (c : approx_sequence u) {β : algebraic_structure_data_centralizer_adjoin_approximation m n ℚ} (h : ad_mul_vec_swap_right u = mod_p_map β) : ∃ B, β = map_int_to_rat B := by
  choose B e using fun i j => cauchy_seq_rat_is_int (fun N => u N i j) (fun N N' p d => c N N' p d i j) (q := β i j) (congrFun₂ h i j)
  exact ⟨Matrix.of B, Matrix.ext e⟩
theorem exists_integer_vector_from_rational_vector (c : approx_sequence u) {a : vec_2 n ℤ} {b : vec_2 m ℚ} (h : ad_mul_vec_swap_right u *ᵥ semiconj_map (cast_vec_int_to_rat a) = semiconj_map b) : ∃ B, b = cast_vec_int_to_rat B := by
  rw [← limit_of_constant_seq, ← limit_of_pointwise_mul_eq_mul_limit] at h
  choose B e using fun i => cauchy_seq_rat_is_int (fun N => (u N *ᵥ a) i) (fun N N' p d => approx_cong_vec_mul (c N N' p d) a i) (q := b i) (congrFun h i)
  exact ⟨B, funext e⟩
theorem lift_factorization_existence {M : Type} [AddCommGroup M] [Module ℚ M] {d : ℕ} (h : 0 < d) {x y : M} : (d : ℚ) • x = (d : ℚ) • y ↔ x = y :=
  (Nat.cast_ne_zero.2 h.ne').isUnit.smul_left_cancel
theorem exists_common_denominator_for_two_vectors (x : vec_2 n ℚ) (x' : vec_2 m ℚ) : ∃ (d : ℕ) (A : vec_2 n ℤ) (A' : vec_2 m ℤ), 0 < d ∧ cast_vec_int_to_rat A = (d : ℚ) • x ∧
    cast_vec_int_to_rat A' = (d : ℚ) • x' := by
  obtain ⟨d, p, r, h⟩ := matrix_quadratic_form_bounds.poly_q.rational_matrix_denominator_bound (Sum.elim x x')
  exact ⟨d, r ∘ .inl, r ∘ .inr, p, funext fun i => (h (.inl i)).symm, funext fun i => (h (.inr i)).symm⟩
theorem exists_common_denominator_for_two_matrices (α β : algebraic_structure_data_centralizer_adjoin_approximation m n ℚ) : ∃ (d : ℕ) (A B : algebraic_structure_data_centralizer_adjoin_approximation m n ℤ), 0 < d ∧ map_int_to_rat A = (d : ℚ) • α ∧ map_int_to_rat B = (d : ℚ) • β := by
  obtain ⟨d, p, r, h⟩ := matrix_quadratic_form_bounds.poly_q.rational_matrix_denominator_bound (Sum.elim (fun p : Fin m × Fin n => α p.1 p.2) fun p : Fin m × Fin n => β p.1 p.2)
  exact ⟨d, of fun i j => r (.inl (i, j)), of fun i j => r (.inr (i, j)), p, Matrix.ext fun i j => (h (.inl (i, j))).symm,
    Matrix.ext fun i j => (h (.inr (i, j))).symm⟩

end almost_complex_lattice_automorphic.transfer_structure_congruence
