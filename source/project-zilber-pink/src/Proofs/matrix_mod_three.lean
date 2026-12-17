import Proofs.frobenius_height_conjecture_2
import Proofs.p_adic_nilpotent_approx
import Proofs.nilpotency_trace_criterion
import Proofs.scalar_mul_congruence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.E.mod_three_cancellation_stabilizer
open Matrix Filter Topology almost_complex_lattice_automorphic.L
open frobenius_lift_framework (map_int_to_rat)
variable {n : ℕ} {L : structure_alt_jac n}

theorem Q_a_le_J (A : sq_matrix n ℤ) (m : ℕ) : ∃ C : sq_matrix n ℤ, (1 + (3 : ℤ) • A) ^ m - 1 = ((m : ℤ) • 1 + (3 : ℤ) • C) * ((3 : ℤ) • A) := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨C, e⟩ := ih
    refine ⟨C + ((m : ℤ) • 1 + (3 : ℤ) • C) * A, ?_⟩
    rw [pow_succ, eq_add_of_sub_eq e]
    simp only [Nat.cast_succ, add_mul, mul_add, one_mul, mul_one, smul_add, add_smul, smul_mul_assoc, mul_smul_comm, mul_assoc]
    module

theorem bound_qa_le_j_negation_vector_bounds_3 (C : sq_matrix n ℤ) {m : ℕ} (h : ¬ 3 ∣ m) : (((m : ℤ) • 1 + (3 : ℤ) • C : sq_matrix n ℤ)).det ≠ 0 := fun e => by
  have e1 := (Int.castRingHom (ZMod 3)).map_det ((m : ℤ) • 1 + (3 : ℤ) • C : sq_matrix n ℤ)
  have e2 : (Int.castRingHom (ZMod 3)).mapMatrix ((m : ℤ) • 1 + (3 : ℤ) • C : sq_matrix n ℤ) = (m : ZMod 3) • 1 := by
    rw [map_add, map_zsmul, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul (ZMod 3), ← Int.cast_smul_eq_zsmul (ZMod 3) 3,
      show ((3 : ℤ) : ZMod 3) = 0 from rfl, zero_smul, add_zero, Int.cast_natCast]
  rw [e, map_zero, e2, det_smul, det_one, mul_one] at e1
  exact h ((ZMod.natCast_eq_zero_iff m 3).1 (h_natcast_eq e1.symm))
where h_natcast_eq {x : ZMod 3} {k : ℕ} (h : x ^ k = 0) : x = 0 := eq_zero_of_pow_eq_zero h

variable {K : Type} [Field K] [CharZero K]

theorem cancellation_mod_three (S T : sq_matrix n ℤ) (h : S.det ≠ 0) (b : vec_2 n K) (e : (Int.castRingHom K).mapMatrix (S * T) *ᵥ b = 0) :
    (Int.castRingHom K).mapMatrix T *ᵥ b = 0 := by
  rw [map_mul, ← mulVec_mulVec] at e
  refine eq_zero_of_mulVec_eq_zero ?_ e
  rw [← RingHom.map_det]
  exact Int.cast_ne_zero.2 h

theorem level3_element_fixes_z (b : vec_2 n K) (m : ℕ) : m ≠ 0 → ∀ A : sq_matrix n ℤ, (Int.castRingHom K).mapMatrix ((1 + (3 : ℤ) • A) ^ m - 1) *ᵥ b = 0 →
    (Int.castRingHom K).mapMatrix ((3 : ℤ) • A) *ᵥ b = 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro h0 A e
    by_cases h : 3 ∣ m
    · obtain ⟨m, rfl⟩ := h
      have g_inverse_lipschitz : (1 + (3 : ℤ) • A) ^ 3 = 1 + (3 : ℤ) • ((((1 : ℕ) : ℤ) • 1 + (3 : ℤ) • (A + A * A)) * ((3 : ℤ) • A)) := by
        simp only [pow_succ, pow_zero, Nat.cast_one, add_mul, mul_add, one_mul, mul_one, smul_add, smul_mul_assoc, mul_smul_comm,
          mul_assoc]
        module
      rw [pow_mul, g_inverse_lipschitz] at e
      have eventually_property_c_at_top := ih m (by omega) (by omega) _ e
      rw [map_zsmul, smul_mulVec, ← Int.cast_smul_eq_zsmul K, smul_eq_zero_iff_right (by norm_num)] at eventually_property_c_at_top
      exact cancellation_mod_three _ _ (bound_qa_le_j_negation_vector_bounds_3 _ (by norm_num)) b eventually_property_c_at_top
    · obtain ⟨C, e1⟩ := Q_a_le_J A m
      rw [e1] at e
      exact cancellation_mod_three _ _ (bound_qa_le_j_negation_vector_bounds_3 C h) b e

def compatible_embedding_structure (V : Set (vec_2 n K)) (V' : Submodule K (vec_2 n K)) : Submodule K (sq_matrix n K) where
  carrier := {A | ∀ x ∈ V, A *ᵥ x ∈ V'}
  add_mem' h h' x m := by rw [add_mulVec]; exact V'.add_mem (h x m) (h' x m)
  zero_mem' x _ := by rw [zero_mulVec]; exact V'.zero_mem
  smul_mem' c _ h x m := by rw [smul_mulVec]; exact V'.smul_mem c (h x m)

theorem int_matrix_map_naturality (γ : gl_int n) : (map_int_to_rat γ.1).map (Rat.cast : ℚ → K) = gl_int_to_matrix_R K γ := by
  ext i j; simp [map_int_to_rat]

theorem ad_mem_adjoin_range_ad {Γ : Subgroup (gl_int n)} (h : ∀ x, ad L ℚ x ∈ Submodule.span ℚ {A | ∃ γ ∈ Γ, A = map_int_to_rat γ.1 - 1})
    (S : Submodule K (sq_matrix n K)) (hS : ∀ γ ∈ Γ, gl_int_to_matrix_R K γ - 1 ∈ S) (y : vec_2 n K) : ad L K y ∈ S := by
  have k : ∀ A ∈ Submodule.span ℚ {A | ∃ γ ∈ Γ, A = map_int_to_rat γ.1 - 1}, (Rat.castHom K).mapMatrix A ∈ S := fun A m => by
    induction m using Submodule.span_induction with
    | mem A m =>
      obtain ⟨γ, m, rfl⟩ := m
      rw [map_sub, map_one]
      have := hS γ m
      rwa [← int_matrix_map_naturality] at this
    | zero => rw [map_zero]; exact S.zero_mem
    | add A B _ _ a b => rw [map_add]; exact S.add_mem a b
    | smul c A _ a =>
      have : (Rat.castHom K).mapMatrix (c • A) = (c : K) • (Rat.castHom K).mapMatrix A := by ext i j; simp
      rw [this]; exact S.smul_mem _ a
  refine S.sum_mem fun i _ => S.smul_mem _ ?_
  convert k _ (h (Pi.single i 1)) using 1
  ext p q
  simp [ad, Matrix.sum_apply, Pi.single_apply]

variable {l : ℕ} [Fact l.Prime]

theorem shift_deriv {J : vec_2 n ℝ} (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) (X : sq_matrix n ℚ_[l]) (t : ℕ → ℚ_[l]) (a : ℕ → sq_matrix n ℚ_[l])
    (h : ∀ i, t i ≠ 0 ∧ parabolic_automorphism_structure L (1 + t i • a i)) (ht : Tendsto t atTop (𝓝 0)) (ha : Tendsto a atTop (𝓝 X)) :
    ∃ y, X = ad L ℚ_[l] y := by
  refine derivation_is_inner_simultaneous_diagonalization_lie left_kernel_of_one_minus_eps fun x => ?_
  have c0 : Continuous (ad L ℚ_[l]) := (ad_linear_map_simultaneous_diagonalization_lie L ℚ_[l]).continuous_on_pi
  have c1 : Continuous fun A : sq_matrix n ℚ_[l] => ad L ℚ_[l] (A *ᵥ x) := c0.comp (continuous_id.matrix_mulVec continuous_const)
  have t1 := (c1.tendsto X).comp ha
  have t2 := ((ha.mul_const (ad L ℚ_[l] x)).sub (ha.const_mul (ad L ℚ_[l] x))).sub (ht.smul (t1.mul ha))
  rw [zero_smul, sub_zero] at t2
  refine tendsto_nhds_unique t1 (t2.congr fun i => ?_)
  refine smul_right_injective _ (h i).1 ?_
  have e := (h i).2 x
  simp only [add_mulVec, one_mulVec, smul_mulVec, ad_additive_adjoint_structure_constants, ad_smul_linear_bilinear_symplectic_bounds, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
    mul_smul_comm] at e
  simp only [Function.comp]
  linear_combination (norm := module) e

open p_adic_complete_regular

variable (l) in
def beta_characterization_via_ring_hom (Γ : Subgroup (gl_int n)) : Submonoid (sq_matrix n ℚ_[l]) where
  carrier := {g | ∃ γ ∈ Γ, g = gl_int_to_matrix_R ℚ_[l] γ}
  one_mem' := ⟨1, Γ.one_mem, gl_int_to_matrix_R_one.symm⟩
  mul_mem' := by
    rintro _ _ ⟨γ, m, rfl⟩ ⟨δ, m', rfl⟩
    exact ⟨_, Γ.mul_mem m m', (gl_int_to_matrix_R_mul γ δ).symm⟩

theorem submonoid_image_property (Γ : Subgroup (gl_int n)) : shift_le_out (beta_characterization_via_ring_hom l Γ) := by
  rintro _ ⟨γ, m, rfl⟩
  exact ⟨(nat_le_pow_T zero_le_one).2 fun i j => Padic.norm_int_le_one _, _, ⟨_, Γ.inv_mem m, rfl⟩, gl_int_to_matrix_R_inv γ⟩

theorem cocycle_ray_open : p_adic_approximation_property_frobenius_height_conjectures_2 := by
  intro D l _ Γ le sp
  have property_N : ∀ γ ∈ Γ, preserves_structure D.L D.y₀ γ ∧ congruent_mod_n 3 γ.1 1 := fun γ m => ((field_property_instance D 3).1 γ).1 (le m)
  have hm : ∀ g ∈ beta_characterization_via_ring_hom l Γ, parabolic_automorphism_structure D.L g := by
    rintro _ ⟨γ, m, rfl⟩
    exact ad_int_equivariance (property_N γ m).1
  have extract_witness_from_existential_bounded_field_degree_framework := submonoid_image_property (l := l) Γ
  obtain ⟨W, hW⟩ : ∃ W : Submodule ℚ_[l] (vec_2 D.n ℚ_[l]), ∀ x, x ∈ W ↔ topologically_nilpotent_approx l (beta_characterization_via_ring_hom l Γ) (ad D.L ℚ_[l] x) :=
    ⟨(tangent_space_def l (beta_characterization_via_ring_hom l Γ)).comap (ad_linear_map_simultaneous_diagonalization_lie D.L ℚ_[l]), fun _ => Iff.rfl⟩
  have id : ∀ y, ad D.L ℚ_[l] y ∈ compatible_embedding_structure (W : Set (vec_2 D.n ℚ_[l])) W := ad_mem_adjoin_range_ad sp _ fun γ m x max_bound_bounded_arithmetic_instances_3_2 => by
    rw [sub_mulVec, one_mulVec]
    refine W.sub_mem ((hW _).2 ?_) max_bound_bounded_arithmetic_instances_3_2
    rw [ad_conjugation_by_int (property_N γ m).1]
    exact ((hW x).1 max_bound_bounded_arithmetic_instances_3_2).conj extract_witness_from_existential_bounded_field_degree_framework ⟨γ, m, rfl⟩ ⟨_, Γ.inv_mem m, rfl⟩ (gl_int_to_matrix_R_inv γ).1
  obtain ⟨o, one_le_I_one, one_le_two_pow_nat⟩ := exists_orthogonal_complement_involution (K := ℚ_[l]) D.mem
  have z : ∀ b ∈ o W, b = 0 := fun b graded_alg_hom_iterated => by
    have matrix_right_inverse : ∀ w ∈ W, ad D.L ℚ_[l] w *ᵥ b = 0 := fun w complement_wrt_subalgebra_sup =>
      eq_zero_of_mulVec_eq_zero (M_nonsingular (R := ℚ_[l]) D.mem) (funext fun i => by
        have e := ad_skew_orthogonality (L := D.L) w (Pi.single i 1) b
        rw [ad_antisymmetric_simultaneous_diagonalization_lie, neg_dotProduct, (one_le_I_one W b).1 graded_alg_hom_iterated _ (id _ w complement_wrt_subalgebra_sup), neg_inj] at e
        simpa using e.symm)
    have matrix_left_inverse : ∀ y, ad D.L ℚ_[l] y ∈ compatible_embedding_structure {b} ⊥ := ad_mem_adjoin_range_ad sp _ fun γ m x max_bound_bounded_arithmetic_instances_3_2 => by
      obtain rfl : x = b := max_bound_bounded_arithmetic_instances_3_2
      obtain ⟨j, ring_int_embedding, disjoint_complement_and_subgroup⟩ := nat_poly_bound_growth_bound_predicates extract_witness_from_existential_bounded_field_degree_framework ⟨γ, m, rfl⟩ (pow_pos (height_zero_real (l := l)) 2)
      obtain ⟨a, X, a1, a2, a3⟩ := theta_log_map (l := l) disjoint_complement_and_subgroup.le
      have admissible_from_relation : ∀ k, 1 + (l : ℚ_[l]) ^ k • a k ∈ beta_characterization_via_ring_hom l Γ := fun k => by
        rw [a1]; exact pow_mem (pow_mem (show gl_int_to_matrix_R ℚ_[l] γ ∈ beta_characterization_via_ring_hom l Γ from ⟨γ, m, rfl⟩) j) _
      obtain ⟨w, rfl⟩ := shift_deriv D.mem X _ a (fun k => ⟨pow_ne_zero k p_adic_prime_nonzero, hm _ (admissible_from_relation k)⟩) l_pow_tendsto_zero a2
      have e1 := a3 (of fun i _ => x i) (Matrix.ext fun i _ => congrFun (matrix_right_inverse w ((hW w).2 (topologically_nilpotent_approx.topologically_nilpotent_approx_limit admissible_from_relation a2))) i)
      have e2 : (gl_int_to_matrix_R ℚ_[l] γ ^ j - 1) *ᵥ x = 0 := funext fun i => congrFun (congrFun e1 i) i
      choose A hA using (property_N γ m).2
      have g_inverse_lipschitz : γ.1 - 1 = (3 : ℤ) • (of A : sq_matrix D.n ℤ) := Matrix.ext fun p q => hA p q
      have eventually_property_c_at_top := level3_element_fixes_z x j ring_int_embedding.ne' (of A) (by rw [← g_inverse_lipschitz, add_sub_cancel, map_sub, map_pow, map_one]; exact e2)
      rw [← g_inverse_lipschitz, map_sub, map_one] at eventually_property_c_at_top
      exact eventually_property_c_at_top
    refine ad_trivial_kernel D.mem (matrix_bilinear_form_injective fun u v => ?_)
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, show ad D.L ℚ_[l] v *ᵥ b = 0 from matrix_left_inverse v b rfl, neg_zero, zero_mulVec]
  have al : ∀ y, y ∈ W := fun y => by
    rw [← one_le_two_pow_nat W, one_le_I_one]
    intro x max_bound_bounded_arithmetic_instances_3_2
    rw [z x max_bound_bounded_arithmetic_instances_3_2, zero_dotProduct]
  obtain ⟨ε, e0, h⟩ := p_adic_complete_regular.cocycle_ray_open (l := l) extract_witness_from_existential_bounded_field_degree_framework {g | parabolic_automorphism_structure D.L g} (fun g m x max_bound_bounded_arithmetic_instances_3_2 => (hm g m).mul max_bound_bounded_arithmetic_instances_3_2) fun X t a h1 h2 h3 => by
    obtain ⟨y, rfl⟩ := shift_deriv D.mem X t a h1 h2 h3
    exact (hW y).1 (al y)
  refine ⟨ε, e0, fun g component_x d ε' e' => ?_⟩
  obtain ⟨_, ⟨γ, m, rfl⟩, d'⟩ := h g component_x.2 ((matrix_norm_lt_iff_entries_lt e0).2 d).le ε' e'
  refine ⟨γ, m, ?_⟩
  rw [theta_linear_map, int_matrix_map_naturality]
  exact (matrix_norm_lt_iff_entries_lt e').1 d'

end almost_complex_lattice_automorphic.E.mod_three_cancellation_stabilizer
