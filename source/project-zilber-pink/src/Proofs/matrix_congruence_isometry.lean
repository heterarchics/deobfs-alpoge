import Mathlib
import Proofs.galois_descent_valuation_6
import Proofs.complex_automorphism_extension
import Proofs.countable_field_automorphism

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit
open Matrix data_bundle_almost_complex_lattice_automorphic
open Top (filtration_structure_filtration_weight_decomposition)


theorem mod_congruence_iff_map_eq {n N : ℕ} {A B : sq_matrix n ℤ} :
    congruent_mod_n N A B ↔ (Int.castRingHom (ZMod N)).mapMatrix A = (Int.castRingHom (ZMod N)).mapMatrix B := by
  constructor
  · intro h
    ext i j
    have := h i j
    rw [Matrix.sub_apply] at this
    simpa [RingHom.mapMatrix_apply] using (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 (dvd_sub_comm.1 this)
  · intro h i j
    have := congrFun (congrFun h i) j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast] at this
    rw [Matrix.sub_apply]
    exact dvd_sub_comm.1 ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 this)

theorem right_cancellation_nonzero_det_galois_descent_and_valuation_bounds {n : ℕ} {X S : sq_matrix n ℤ} (h : X * S = 0) (d : S.det ≠ 0) : X = 0 := by
  have e : X * (S * S.adjugate) = 0 := by rw [← Matrix.mul_assoc, h, Matrix.zero_mul]
  rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one] at e
  ext i j
  have := congrFun (congrFun e i) j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, mul_eq_zero] at this
  exact this.resolve_left d

theorem prime_power_identity_implies_zero {n : ℕ} (X : sq_matrix n ℤ) (p : ℕ) (hp : p.Prime) (h3 : congruent_mod_n 3 X 0) (h : (X + 1) ^ p = 1) : X = 0 := by
  set φ := (Int.castRingHom (ZMod 3)).mapMatrix (m := Fin n)
  have hX : φ X = 0 := by rw [← map_zero φ]; exact mod_congruence_iff_map_eq.1 h3
  by_cases two_pow_le_ack_three : p = 3
  · subst two_pow_le_ack_three
    obtain ⟨B, rfl⟩ : ∃ B : sq_matrix n ℤ, X = (3 : ℤ) • B := ⟨Matrix.of fun i j => X i j / 3, by
      ext i j
      have := h3 i j
      rw [Matrix.sub_apply, Matrix.zero_apply, sub_zero] at this
      have h' : (3 : ℤ) ∣ X i j := by exact_mod_cast this
      simpa using (Int.mul_ediv_cancel' h').symm⟩
    have e : (9 : ℤ) • (B * (1 + (3 : ℤ) • B + (3 : ℤ) • B ^ 2)) = 0 := by
      rw [← sub_eq_zero.2 h]
      noncomm_ring
    have e' : B * (1 + (3 : ℤ) • B + (3 : ℤ) • B ^ 2) = 0 := by
      ext i j
      have := congrFun (congrFun e i) j
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, mul_eq_zero] at this
      simpa using this
    have hB : B = 0 := by
      refine right_cancellation_nonzero_det_galois_descent_and_valuation_bounds e' fun d => ?_
      have : φ (1 + (3 : ℤ) • B + (3 : ℤ) • B ^ 2) = 1 := by
        have power_p_minus_one_in_closure : ∀ M : sq_matrix n (ZMod 3), (3 : ℤ) • M = 0 := fun M => by
          ext i j
          simp only [Matrix.smul_apply, Matrix.zero_apply, zsmul_eq_mul]
          rw [show ((3 : ℤ) : ZMod 3) = 0 from rfl, zero_mul]
        simp only [map_add, map_one, map_zsmul, map_pow, power_p_minus_one_in_closure, add_zero]
      have d' := congrArg (Int.castRingHom (ZMod 3)) d
      rw [RingHom.map_det, this, Matrix.det_one, map_zero] at d'
      exact one_ne_zero d'
    simp [hB]
  · let S : sq_matrix n ℤ := ∑ m ∈ Finset.range p, X ^ m * ((p.choose (m + 1) : ℕ) : sq_matrix n ℤ)
    have hS : X * S = 0 := by
      have e := (Commute.one_right X).add_pow p
      rw [Finset.sum_range_succ'] at e
      simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, h] at e
      have e2 : ∑ m ∈ Finset.range p, X ^ (m + 1) * ((p.choose (m + 1) : ℕ) : sq_matrix n ℤ) = 0 := by
        simpa using e.symm
      rw [← e2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [pow_succ', Matrix.mul_assoc]
    refine right_cancellation_nonzero_det_galois_descent_and_valuation_bounds hS fun d => ?_
    have quasiconvex_descendant : φ S = ((p : ℕ) : sq_matrix n (ZMod 3)) := by
      simp only [S, map_sum, map_mul, map_pow, map_natCast, hX]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; simp [zero_pow hb]
      · intro h0; exact absurd (Finset.mem_range.2 hp.pos) h0
    have d' := congrArg (Int.castRingHom (ZMod 3)) d
    rw [RingHom.map_det, quasiconvex_descendant, map_zero, ← Matrix.diagonal_natCast, Matrix.det_diagonal, Finset.prod_const] at d'
    have : ((p : ℕ) : ZMod 3) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h_positivity_bound
      exact two_pow_le_ack_three ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h_positivity_bound).symm
    exact pow_ne_zero _ this d'

theorem finite_order_congruent_one_is_one {n : ℕ} (γ : GL (Fin n) ℤ) (h3 : congruent_mod_n 3 γ.1 1) (hf : IsOfFinOrder γ) : γ = 1 := by
  by_contra kernel_nonzero
  have ho : orderOf γ ≠ 1 := fun h => kernel_nonzero (orderOf_eq_one_iff.1 h)
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd ho
  have hδ : orderOf (γ ^ (orderOf γ / p)) = p := orderOf_pow_orderOf_div hf.orderOf_pos.ne' hpd
  have abs_le_one_cases : ∀ k : ℕ, congruent_mod_n 3 (γ ^ k).1 1 := fun k => by
    rw [mod_congruence_iff_map_eq, Units.val_pow_eq_pow_val, map_pow, mod_congruence_iff_map_eq.1 h3, map_one, one_pow]
  have := prime_power_identity_implies_zero ((γ ^ (orderOf γ / p)).1 - 1) p hp (fun i j => by simpa using abs_le_one_cases _ i j)
    (by
      have hq := pow_orderOf_eq_one (γ ^ (orderOf γ / p))
      rw [hδ] at hq
      rw [sub_add_cancel, ← Units.val_pow_eq_pow_val, hq, Units.val_one])
  have h1 : γ ^ (orderOf γ / p) = 1 := Units.ext (by simpa [sub_eq_zero] using this)
  rw [h1, orderOf_one] at hδ
  exact hp.one_lt.ne hδ

theorem posdef_lower_bound_galois_descent_and_valuation_bounds {n : ℕ} (Q : sq_matrix n ℝ) (hQ : Q.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : vec_2 n ℝ, c * ‖x‖ ^ 2 ≤ x ⬝ᵥ (Q *ᵥ x) := by
  set f : vec_2 n ℝ → ℝ := fun x => x ⬝ᵥ (Q *ᵥ x) with hfd
  have hf : Continuous f := by fun_prop
  have hom : ∀ (a : ℝ) x, f (a • x) = a ^ 2 * f x := by
    intro a x; simp only [f, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  by_cases hS : (Metric.sphere (0 : vec_2 n ℝ) 1).Nonempty
  · obtain ⟨x₀, hx₀, exists_orthogonal_nilpotent_element⟩ := (isCompact_sphere (0 : vec_2 n ℝ) 1).exists_isMinOn hS hf.continuousOn
    have x0 : x₀ ≠ 0 := by rintro rfl; simp at hx₀
    have c0 : 0 < f x₀ := by simpa [f] using hQ.dotProduct_mulVec_pos x0
    refine ⟨f x₀, c0, fun x => ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp [f]
    · have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
      have hm := isMinOn_iff.1 exists_orthogonal_nilpotent_element (‖x‖⁻¹ • x) (by simp [norm_smul, hn.ne'])
      rw [hom] at hm
      calc f x₀ * ‖x‖ ^ 2 ≤ ‖x‖⁻¹ ^ 2 * f x * ‖x‖ ^ 2 := by gcongr
        _ = f x := by field_simp
  · refine ⟨1, one_pos, fun x => ?_⟩
    have : x = 0 := by
      by_contra hx
      exact hS ⟨‖x‖⁻¹ • x, by simp [norm_smul, (norm_pos_iff.2 hx).ne']⟩
    subst this; simp [f]

theorem isometry_integer_matrices_finite {n : ℕ} (Q : sq_matrix n ℝ) (hQ : Q.PosDef) :
    {A : sq_matrix n ℤ | ∀ z : vec_2 n ℝ, (A.map (Int.castRingHom ℝ) *ᵥ z) ⬝ᵥ (Q *ᵥ (A.map (Int.castRingHom ℝ) *ᵥ z)) =
      z ⬝ᵥ (Q *ᵥ z)}.Finite := by
  obtain ⟨c, c0, hc⟩ := posdef_lower_bound_galois_descent_and_valuation_bounds Q hQ
  set K : ℝ := ∑ j : Fin n, |(Pi.single j (1 : ℝ) : vec_2 n ℝ) ⬝ᵥ (Q *ᵥ Pi.single j 1)| / c
  set B : ℤ := (⌈K⌉₊ : ℤ)
  refine (Set.finite_Icc (α := Fin n → Fin n → ℤ) (fun _ _ => -B) (fun _ _ => B)).subset fun (A : sq_matrix n ℤ) hA => ?_
  have extract_witness_from_existential_bounded_field_degree_framework : ∀ i j, |A i j| ≤ B := by
    intro i j
    have hcol := hA (Pi.single j 1)
    rw [Matrix.mulVec_single_one] at hcol
    have h1 : c * ‖(A.map (Int.castRingHom ℝ)).col j‖ ^ 2 ≤ |(Pi.single j (1 : ℝ) : vec_2 n ℝ) ⬝ᵥ (Q *ᵥ Pi.single j 1)| :=
      (hc _).trans (hcol.le.trans (le_abs_self _))
    have h2 : ‖(A.map (Int.castRingHom ℝ)).col j‖ ^ 2 ≤ K := by
      refine ((le_div_iff₀' c0).2 h1).trans ?_
      exact Finset.single_le_sum (f := fun j : Fin n => |(Pi.single j (1 : ℝ) : vec_2 n ℝ) ⬝ᵥ (Q *ᵥ Pi.single j 1)| / c)
        (fun j _ => div_nonneg (abs_nonneg _) c0.le) (Finset.mem_univ j)
    have h3 : ((A i j : ℝ)) ^ 2 ≤ K := by
      refine le_trans ?_ h2
      have := norm_le_pi_norm ((A.map (Int.castRingHom ℝ)).col j) i
      simp only [Matrix.col_apply, Matrix.map_apply, eq_intCast, Real.norm_eq_abs] at this
      calc ((A i j : ℝ)) ^ 2 = |(A i j : ℝ)| ^ 2 := (sq_abs _).symm
        _ ≤ _ := by gcongr
    have h4 : (|A i j| : ℝ) ≤ K := by
      rcases eq_or_ne (A i j) 0 with h0 | h0
      · rw [h0]; simp; exact le_trans (sq_nonneg _) (h0 ▸ h3)
      · have : (1 : ℝ) ≤ |(A i j : ℝ)| := by exact_mod_cast Int.one_le_abs h0
        calc (|A i j| : ℝ) = |(A i j : ℝ)| := by push_cast; rfl
          _ ≤ |(A i j : ℝ)| ^ 2 := by nlinarith
          _ = (A i j : ℝ) ^ 2 := sq_abs _
          _ ≤ K := h3
    have : (|A i j| : ℝ) ≤ (B : ℝ) := h4.trans (by simp [B]; exact Nat.le_ceil K)
    exact_mod_cast this
  exact ⟨fun i j => (abs_le.1 (extract_witness_from_existential_bounded_field_degree_framework i j)).1, fun i j => (abs_le.1 (extract_witness_from_existential_bounded_field_degree_framework i j)).2⟩

theorem action_composition_galois_descent_and_valuation_bounds {n : ℕ} (a b : gl_int n) (y : vec_2 n ℝ) : multiplicative_action_instance (a * b) y = multiplicative_action_instance a (multiplicative_action_instance b y) := by
  show ((a.1 * b.1).map (Int.castRingHom ℝ)) *ᵥ y = (a.1.map (Int.castRingHom ℝ)) *ᵥ ((b.1.map (Int.castRingHom ℝ)) *ᵥ y)
  rw [Matrix.map_mul, Matrix.mulVec_mulVec]

theorem unit_action_identity {n : ℕ} (y : vec_2 n ℝ) : multiplicative_action_instance (1 : gl_int n) y = y := by
  show ((1 : sq_matrix n ℤ).map (Int.castRingHom ℝ)) *ᵥ y = y
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

theorem unit_is_in_group {n : ℕ} {L : structure_alt_jac n} {J₀ : vec_2 n ℝ} : preserves_structure L J₀ 1 := by
  refine ⟨fun x => by simp, ?_⟩
  rw [show multiplicative_action_instance (1 : gl_int n) = id from funext unit_action_identity, Set.image_id]

theorem group_mul_closure {n : ℕ} {L : structure_alt_jac n} {J₀ : vec_2 n ℝ} {a b : gl_int n} (ha : preserves_structure L J₀ a) (hb : preserves_structure L J₀ b) :
    preserves_structure L J₀ (a * b) := by
  refine ⟨fun x => ?_, ?_⟩
  · show a.1 * b.1 * ad L ℤ x = ad L ℤ ((a.1 * b.1) *ᵥ x) * (a.1 * b.1)
    calc a.1 * b.1 * ad L ℤ x = a.1 * (b.1 * ad L ℤ x) := Matrix.mul_assoc _ _ _
      _ = a.1 * (ad L ℤ (b.1 *ᵥ x) * b.1) := by rw [hb.1]
      _ = (a.1 * ad L ℤ (b.1 *ᵥ x)) * b.1 := (Matrix.mul_assoc _ _ _).symm
      _ = (ad L ℤ (a.1 *ᵥ (b.1 *ᵥ x)) * a.1) * b.1 := by rw [ha.1]
      _ = ad L ℤ ((a.1 * b.1) *ᵥ x) * (a.1 * b.1) := by rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  · rw [show multiplicative_action_instance (a * b) = multiplicative_action_instance a ∘ multiplicative_action_instance b from funext (action_composition_galois_descent_and_valuation_bounds a b), Set.image_comp, hb.2, ha.2]

theorem group_inv_closure {n : ℕ} {L : structure_alt_jac n} {J₀ : vec_2 n ℝ} {a : gl_int n} (ha : preserves_structure L J₀ a) : preserves_structure L J₀ a⁻¹ := by
  refine ⟨fun x => ?_, ?_⟩
  · have e := ha.1 ((a⁻¹ : gl_int n).1 *ᵥ x)
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] at e
    calc (a⁻¹ : gl_int n).1 * ad L ℤ x = (a⁻¹ : gl_int n).1 * ad L ℤ x * (a.1 * (a⁻¹ : gl_int n).1) := by
          rw [Units.mul_inv, Matrix.mul_one]
      _ = (a⁻¹ : gl_int n).1 * (ad L ℤ x * a.1) * (a⁻¹ : gl_int n).1 := by simp only [Matrix.mul_assoc]
      _ = (a⁻¹ : gl_int n).1 * (a.1 * ad L ℤ ((a⁻¹ : gl_int n).1 *ᵥ x)) * (a⁻¹ : gl_int n).1 := by rw [e]
      _ = ad L ℤ ((a⁻¹ : gl_int n).1 *ᵥ x) * (a⁻¹ : gl_int n).1 := by rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  · ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [← ha.2] at hw
      obtain ⟨v, boolean_component_weight, rfl⟩ := hw
      rwa [← action_composition_galois_descent_and_valuation_bounds, inv_mul_cancel, unit_action_identity]
    · intro hz
      refine ⟨multiplicative_action_instance a z, ?_, ?_⟩
      · rw [← ha.2]; exact ⟨z, hz, rfl⟩
      · rw [← action_composition_galois_descent_and_valuation_bounds, inv_mul_cancel, unit_action_identity]

theorem congruent_one_mul_galois_descent_and_valuation_bounds {n N : ℕ} {A B : sq_matrix n ℤ} (ha : congruent_mod_n N A 1) (hb : congruent_mod_n N B 1) : congruent_mod_n N (A * B) 1 :=
  mod_congruence_iff_map_eq.2 (by rw [map_mul, mod_congruence_iff_map_eq.1 ha, mod_congruence_iff_map_eq.1 hb, map_one, one_mul])

theorem congruent_divisor {n M M' : ℕ} {A B : sq_matrix n ℤ} (hd : M ∣ M') (h : congruent_mod_n M' A B) : congruent_mod_n M A B :=
  fun i j => dvd_trans (Int.natCast_dvd_natCast.2 hd) (h i j)

theorem mem_gamma_implies_conditions {D : data_bundle_almost_complex_lattice_automorphic} {M : ℕ} {γ : gl_int D.n} (h : γ ∈ D.tag_of M) : preserves_structure D.L D.y₀ γ ∧ congruent_mod_n M γ.1 1 := by
  have h' : γ ∈ Subgroup.closure {γ : gl_int D.n | preserves_structure D.L D.y₀ γ ∧ congruent_mod_n M γ.1 1} := h
  clear h
  induction h' using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => exact ⟨unit_is_in_group, fun i j => by simp⟩
  | mul x y _ _ hx hy => exact ⟨group_mul_closure hx.1 hy.1, congruent_one_mul_galois_descent_and_valuation_bounds hx.2 hy.2⟩
  | inv x _ hx =>
    refine ⟨group_inv_closure hx.1, mod_congruence_iff_map_eq.2 ?_⟩
    calc (Int.castRingHom (ZMod M)).mapMatrix (x⁻¹ : gl_int D.n).1
        = (Int.castRingHom (ZMod M)).mapMatrix (x⁻¹ : gl_int D.n).1 * (Int.castRingHom (ZMod M)).mapMatrix x.1 := by
          rw [mod_congruence_iff_map_eq.1 hx.2, map_one, mul_one]
      _ = (Int.castRingHom (ZMod M)).mapMatrix 1 := by rw [← map_mul, Units.inv_mul]

theorem conditions_implies_mem_gamma {D : data_bundle_almost_complex_lattice_automorphic} {M : ℕ} {γ : gl_int D.n} (h1 : preserves_structure D.L D.y₀ γ) (h2 : congruent_mod_n M γ.1 1) : γ ∈ D.tag_of M :=
  Subgroup.subset_closure ⟨h1, h2⟩

theorem group_action_preserves_X_galois_descent_and_valuation_bounds {D : data_bundle_almost_complex_lattice_automorphic} {γ : gl_int D.n} (h : preserves_structure D.L D.y₀ γ) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) : multiplicative_action_instance γ y ∈ D.X := by
  show multiplicative_action_instance γ y ∈ affine_set D.L D.y₀
  rw [← h.2]; exact ⟨y, hy, rfl⟩

theorem ad_expansion_formula_galois_descent_and_valuation_bounds {n : ℕ} (L : structure_alt_jac n) (x : vec_2 n ℤ) : ad L ℤ x = ∑ i, x i • L.c i := by
  simp only [ad]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1

theorem int_to_real_adjoint_lift {n : ℕ} (L : structure_alt_jac n) (g : sq_matrix n ℤ) (h : ∀ x, g * ad L ℤ x = ad L ℤ (g *ᵥ x) * g) (x : vec_2 n ℝ) :
    g.map (Int.castRingHom ℝ) * ad L ℝ x = ad L ℝ (g.map (Int.castRingHom ℝ) *ᵥ x) * g.map (Int.castRingHom ℝ) := by
  set seq_E6_toM := g.map (Int.castRingHom ℝ) with h_g_le_n_2
  set nat_matrix_to_real : Fin n → sq_matrix n ℝ := fun i => (L.c i).map (Int.castRingHom ℝ) with hcR
  have h_ad_eq_sum : ∀ z : vec_2 n ℝ, ad L ℝ z = ∑ i, z i • nat_matrix_to_real i := fun z => rfl
  have hb : ∀ i, g * L.c i = (∑ k, g k i • L.c k) * g := fun i => by
    have e := h (Pi.single i 1)
    have e1 : ad L ℤ (Pi.single i 1) = L.c i := by
      rw [ad_expansion_formula_galois_descent_and_valuation_bounds]; simp [Pi.single_apply]
    have e2 : g *ᵥ Pi.single i 1 = fun k => g k i := by
      funext k; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [e1, e2, ad_expansion_formula_galois_descent_and_valuation_bounds] at e
    exact e
  have h_ceil_bound_4 : ∀ i, seq_E6_toM * nat_matrix_to_real i = (∑ k, (g k i : ℝ) • nat_matrix_to_real k) * seq_E6_toM := fun i => by
    have e := congrArg (Int.castRingHom ℝ).mapMatrix (hb i)
    simp only [map_mul, map_sum, map_zsmul, RingHom.mapMatrix_apply] at e
    simp only [h_g_le_n_2, hcR, e, ← Int.cast_smul_eq_zsmul ℝ]
  calc seq_E6_toM * ad L ℝ x = ∑ i, x i • (seq_E6_toM * nat_matrix_to_real i) := by
        rw [h_ad_eq_sum, Finset.mul_sum]; simp only [Matrix.mul_smul]
    _ = ∑ i, x i • ((∑ k, (g k i : ℝ) • nat_matrix_to_real k) * seq_E6_toM) := by simp only [h_ceil_bound_4]
    _ = ∑ k, ∑ i, (x i * (g k i : ℝ)) • (nat_matrix_to_real k * seq_E6_toM) := by
        simp only [Finset.sum_mul, Matrix.smul_mul, Finset.smul_sum, smul_smul]
        exact Finset.sum_comm
    _ = (∑ k, (seq_E6_toM *ᵥ x) k • nat_matrix_to_real k) * seq_E6_toM := by
        simp only [Finset.sum_mul, Matrix.smul_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Matrix.mulVec, dotProduct, Finset.sum_smul, h_g_le_n_2, Matrix.map_apply, eq_intCast]
        refine Finset.sum_congr rfl fun i _ => by rw [mul_comm]
    _ = ad L ℝ (seq_E6_toM *ᵥ x) * seq_E6_toM := by rw [h_ad_eq_sum]

theorem trace_map_commutes_galois_descent_and_valuation_bounds {n : ℕ} (L : structure_alt_jac n) (i j : Fin n) :
    ((L.c i).map (Int.cast : ℤ → ℝ) * (L.c j).map (Int.cast : ℤ → ℝ)).trace = (((L.c i * L.c j).trace : ℤ) : ℝ) := by
  show ((L.c i).map (Int.castRingHom ℝ) * (L.c j).map (Int.castRingHom ℝ)).trace = _
  rw [← Matrix.map_mul]
  simp [Matrix.trace, Matrix.diag]

theorem bilinear_form_trace_identity_galois_descent_and_valuation_bounds {n : ℕ} (L : structure_alt_jac n) (u w : vec_2 n ℝ) : u ⬝ᵥ (transpose_relation L ℝ *ᵥ w) = (ad L ℝ u * ad L ℝ w).trace := by
  calc u ⬝ᵥ (transpose_relation L ℝ *ᵥ w) = ∑ i, ∑ j, u i * w j * (((L.c i * L.c j).trace : ℤ) : ℝ) := by
        simp only [dotProduct, Matrix.mulVec, transpose_relation, Matrix.of_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = (ad L ℝ u * ad L ℝ w).trace := by
        simp only [ad, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.trace_smul, smul_eq_mul, trace_map_commutes_galois_descent_and_valuation_bounds]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem quadratic_form_invariance_galois_descent_and_valuation_bounds {n : ℕ} (L : structure_alt_jac n) (y : vec_2 n ℝ) (g gi : sq_matrix n ℝ) (h1 : g * gi = 1) (h2 : gi * g = 1)
    (ha : ∀ x, g * ad L ℝ x = ad L ℝ (g *ᵥ x) * g) (hy : g *ᵥ y = y) (z : vec_2 n ℝ) :
    (g *ᵥ z) ⬝ᵥ (-(transpose_relation L ℝ * (1 + (2 : ℝ) • ad L ℝ y ^ 2)) *ᵥ (g *ᵥ z)) =
      z ⬝ᵥ (-(transpose_relation L ℝ * (1 + (2 : ℝ) • ad L ℝ y ^ 2)) *ᵥ z) := by
  set B := (1 + (2 : ℝ) • ad L ℝ y ^ 2) with h_l1_norm_height
  have hc : Commute g (ad L ℝ y) := by have := ha y; rw [hy] at this; exact this
  have hB : Commute g B := (Commute.one_right g).add_right ((hc.pow_right 2).smul_right 2)
  have block_sign_matrix : ∀ w, ad L ℝ (g *ᵥ w) = g * ad L ℝ w * gi := fun w => by
    rw [ha w, Matrix.mul_assoc, h1, Matrix.mul_one]
  have key : ∀ u w : vec_2 n ℝ, (g *ᵥ u) ⬝ᵥ (transpose_relation L ℝ *ᵥ (g *ᵥ w)) = u ⬝ᵥ (transpose_relation L ℝ *ᵥ w) := fun u w => by
    rw [bilinear_form_trace_identity_galois_descent_and_valuation_bounds, bilinear_form_trace_identity_galois_descent_and_valuation_bounds, block_sign_matrix, block_sign_matrix]
    calc (g * ad L ℝ u * gi * (g * ad L ℝ w * gi)).trace = (g * (ad L ℝ u * ad L ℝ w) * gi).trace := by
          congr 1
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc gi g, h2, Matrix.one_mul]
      _ = (ad L ℝ u * ad L ℝ w).trace := by rw [Matrix.trace_mul_cycle, h2, Matrix.one_mul]
  simp only [Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec]
  rw [show B *ᵥ (g *ᵥ z) = g *ᵥ (B *ᵥ z) by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hB.eq], key]

theorem stabilizer_trivial_at_level_3 {D : data_bundle_almost_complex_lattice_automorphic} {y : vec_2 D.n ℝ} (hy : y ∈ D.X) {γ : gl_int D.n} (hγ : γ ∈ D.tag_of 3) (hf : multiplicative_action_instance γ y = y) :
    γ = 1 := by
  have h_cone_admissibility : y ∈ special_mu_set D.L := connectedComponentIn_subset _ _ hy
  have hQ : (-(transpose_relation D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2))).PosDef := h_cone_admissibility.2
  have hmem : ∀ k : ℕ, (γ ^ k).1 ∈ {A : sq_matrix D.n ℤ | ∀ z : vec_2 D.n ℝ, (A.map (Int.castRingHom ℝ) *ᵥ z) ⬝ᵥ
      ((-(transpose_relation D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2))) *ᵥ (A.map (Int.castRingHom ℝ) *ᵥ z)) =
      z ⬝ᵥ ((-(transpose_relation D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2))) *ᵥ z)} := by
    intro k
    have finrank_pos_5 : multiplicative_action_instance (γ ^ k) y = y := by
      induction k with
      | zero => rw [pow_zero]; exact unit_action_identity y
      | succ k ih => rw [pow_succ, action_composition_galois_descent_and_valuation_bounds, hf, ih]
    have hk := mem_gamma_implies_conditions (pow_mem hγ k)
    intro z
    refine quadratic_form_invariance_galois_descent_and_valuation_bounds D.L y _ (((γ ^ k)⁻¹ : gl_int D.n).1.map (Int.castRingHom ℝ)) ?_ ?_ (int_to_real_adjoint_lift D.L _ hk.1.1) finrank_pos_5 z
    · rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
    · rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  have key : ∀ a b : ℕ, a < b → γ ^ a = γ ^ b → IsOfFinOrder γ := fun a b hab e =>
    isOfFinOrder_iff_pow_eq_one.2 ⟨b - a, Nat.sub_pos_of_lt hab, by
      rw [← Nat.add_sub_cancel' hab.le, pow_add] at e
      exact (mul_left_cancel (e.symm.trans (mul_one _).symm))⟩
  have hfin : IsOfFinOrder γ := by
    by_contra hno
    have inj : Function.Injective fun k : ℕ => (γ ^ k).1 := by
      intro a b hab
      have e : γ ^ a = γ ^ b := Units.ext hab
      by_contra kernel_nonzero
      rcases Nat.lt_or_gt_of_ne kernel_nonzero with h | h
      · exact hno (key a b h e)
      · exact hno (key b a h e.symm)
    exact Set.infinite_of_injective_forall_mem inj hmem (isometry_integer_matrices_finite _ hQ)
  exact finite_order_congruent_one_is_one γ (mem_gamma_implies_conditions hγ).2 hfin

theorem relation_transitive_galois_descent_and_valuation_bounds {κ : Type} {a b c : κ → ℂ} (h1 : matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds a b) (h2 : matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds b c) : matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds a c := by
  obtain ⟨s, hs, rfl⟩ := h1
  obtain ⟨t, ht, rfl⟩ := h2
  exact ⟨t * s, mul_ne_zero ht hs, by rw [smul_smul]⟩

theorem ratio_eq_under_proportionality {κ : Type} {a b : κ → ℂ} (h : matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds a b) (i j : κ) : b i / b j = a i / a j := by
  obtain ⟨s, hs, rfl⟩ := h
  simp only [Pi.smul_apply, smul_eq_mul]
  exact mul_div_mul_left _ _ hs

theorem proportionality_preserved_by_galois {κ : Type} (x : κ → ℂ) (σ : fixed_weight_structure) (h : ∀ i j, σ (x i / x j) = x i / x j) :
    matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds x (fun i => σ (x i)) := by
  by_cases hx : ∃ j, x j ≠ 0
  · obtain ⟨j, hj⟩ := hx
    have h_sigma_ne_zero : σ (x j) ≠ 0 := (map_ne_zero σ).2 hj
    refine ⟨σ (x j) / x j, div_ne_zero h_sigma_ne_zero hj, funext fun i => ?_⟩
    have e := h i j
    rw [map_div₀, div_eq_div_iff h_sigma_ne_zero hj] at e
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination e
  · simp only [not_exists, not_not] at hx
    refine ⟨1, one_ne_zero, funext fun i => ?_⟩
    simp [hx i]

theorem unique_integer_sequence_mod_N {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) {σ : fixed_weight_structure} {y : vec_2 D.n ℝ} {u u' : ℕ → sq_matrix D.n ℤ}
    (hu : C.is_Galois_equivariant_pair σ y y u) (hu' : C.is_Galois_equivariant_pair σ y y u') {N : ℕ} (hN : 0 < N) : congruent_mod_n N (u N) (u' N) := by
  have hy := (C.wf σ y y u hu).1
  obtain ⟨u₁, h1, h_coeff_eq_15⟩ := C.inv σ y y u hu
  have hm := C.mul σ.symm σ y y y u₁ u' h1 hu'
  rw [show σ.symm.trans σ = RingEquiv.refl ℂ from RingEquiv.ext fun a => σ.apply_symm_apply a] at hm
  obtain ⟨γ, hγ, gamma_fixes_y, h_update_preserves_bound⟩ := (C.one y hy y _).1 hm
  have h_gamma_bound_6 := stabilizer_trivial_at_level_3 hy hγ gamma_fixes_y.symm
  subst h_gamma_bound_6
  have e1 : congruent_mod_n N (u' N * u₁ N) 1 := h_update_preserves_bound N hN
  have e2 : congruent_mod_n N (u₁ N * u N) 1 := h_coeff_eq_15 N hN
  rw [mod_congruence_iff_map_eq] at e1 e2 ⊢
  calc (Int.castRingHom (ZMod N)).mapMatrix (u N)
      = (Int.castRingHom (ZMod N)).mapMatrix (u' N * u₁ N) * (Int.castRingHom (ZMod N)).mapMatrix (u N) := by
        rw [e1, map_one, one_mul]
    _ = (Int.castRingHom (ZMod N)).mapMatrix (u' N) * (Int.castRingHom (ZMod N)).mapMatrix (u₁ N * u N) := by
        rw [map_mul, map_mul, mul_assoc]
    _ = (Int.castRingHom (ZMod N)).mapMatrix (u' N) := by rw [e2, map_one, mul_one]

theorem existence_of_galois_stable_solution {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) {k : filtration_structure_filtration_weight_decomposition} {y : vec_2 D.n ℝ} (opaque_X_property_from_group_data : C.monotone_predicate_le k y) {M : ℕ} (hM : 0 < M) (h3 : 3 ∣ M)
    {σ : fixed_weight_structure} (hk : stabilizer_of_coloring k σ) (hζ : σ (C.ζ M) = C.ζ M) :
    ∃ γ ∈ D.tag_of 3, ∃ u, C.is_Galois_equivariant_pair σ y (multiplicative_action_instance γ y) u ∧ congruent_mod_n M (u M) 1 ∧
      matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (fun i => σ (C.θ M y i)) (C.θ M (multiplicative_action_instance γ y)) := by
  obtain ⟨hy, -, zeta_in_ball, hr⟩ := opaque_X_property_from_group_data
  obtain ⟨y', u, hm, hc⟩ := (C.ex M σ hM h3 hζ).1 y hy
  have hconj := (C.ex M σ hM h3 hζ).2 y y' u hm hc
  have hc3 : congruent_mod_n 3 (u 3) 1 := (C.wf σ y y' u hm).2.2.1
  have ex_result := (C.ex 3 σ (by norm_num) dvd_rfl (hk _ zeta_in_ball)).2 y y' u hm hc3
  have hp3 : matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (C.θ 3 y) (C.θ 3 y') :=
    relation_transitive_galois_descent_and_valuation_bounds (proportionality_preserved_by_galois (C.θ 3 y) σ fun i j => hk _ (hr i j)) ex_result.2.2
  obtain ⟨γ, hγ, rfl⟩ := ((C.base 3 (by norm_num) dvd_rfl).1.sep y hy y' hconj.2.1).1 hp3
  exact ⟨γ, hγ, u, hm, hc, hconj.2.2⟩

theorem ratio_independent_of_gamma {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) {M : ℕ} (hM : 0 < M) (h3 : 3 ∣ M) {y : vec_2 D.n ℝ} (hy : y ∈ D.X)
    {γ γ₀ : gl_int D.n} (hγ : γ ∈ D.tag_of 3) (bdd_above_cond : γ₀ ∈ D.tag_of 3) (he : congruent_mod_n M γ.1 γ₀.1) (i j : Fin (C.r M)) :
    C.θ M (multiplicative_action_instance γ y) i / C.θ M (multiplicative_action_instance γ y) j = C.θ M (multiplicative_action_instance γ₀ y) i / C.θ M (multiplicative_action_instance γ₀ y) j := by
  have hδ : γ * γ₀⁻¹ ∈ D.tag_of M := conditions_implies_mem_gamma (mem_gamma_implies_conditions (mul_mem hγ (inv_mem bdd_above_cond))).1 (mod_congruence_iff_map_eq.2 (by
      rw [Units.val_mul, map_mul, mod_congruence_iff_map_eq.1 he, ← map_mul, Units.mul_inv]))
  have hx₀ : multiplicative_action_instance γ₀ y ∈ D.X := group_action_preserves_X_galois_descent_and_valuation_bounds (mem_gamma_implies_conditions bdd_above_cond).1 hy
  have hx : multiplicative_action_instance γ y ∈ D.X := group_action_preserves_X_galois_descent_and_valuation_bounds (mem_gamma_implies_conditions hγ).1 hy
  have embed_extended_into_augmented := ((C.base M hM h3).1.sep _ hx₀ _ hx).2 ⟨γ * γ₀⁻¹, hδ, by rw [← action_composition_galois_descent_and_valuation_bounds, inv_mul_cancel_right]⟩
  exact ratio_eq_under_proportionality embed_extended_into_augmented i j

theorem ratio_is_integral_over_Q {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) {k : filtration_structure_filtration_weight_decomposition} {y : vec_2 D.n ℝ} (opaque_X_property_from_group_data : C.monotone_predicate_le k y) {M : ℕ} (hM : 0 < M) (h3 : 3 ∣ M)
    (i j : Fin (C.r M)) : IsIntegral ℚ (C.θ M y i / C.θ M y j) := by
  have hy := opaque_X_property_from_group_data.1
  haveI : FiniteDimensional ℚ k := opaque_X_property_from_group_data.2.1
  have hζ : IsIntegral ℚ (C.ζ M) := (C.base M hM h3).2.isIntegral
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {C.ζ M}) := IntermediateField.adjoin.finiteDimensional hζ
  set k' : filtration_structure_filtration_weight_decomposition := k ⊔ IntermediateField.adjoin ℚ {C.ζ M} with hk'
  haveI : FiniteDimensional ℚ k' := inferInstance
  haveI : NeZero M := ⟨hM.ne'⟩
  classical
  let g : sq_matrix D.n (ZMod M) → ℂ := fun c => if h : ∃ γ ∈ D.tag_of 3, (Int.castRingHom (ZMod M)).mapMatrix γ.1 = c then
      C.θ M (multiplicative_action_instance h.choose y) i / C.θ M (multiplicative_action_instance h.choose y) j else 0
  have h_stability : {z | ∃ σ : ℂ ≃+* ℂ, (∀ e ∈ k'.toSubfield, σ e = e) ∧ z = σ (C.θ M y i / C.θ M y j)} ⊆ Set.range g := by
    rintro z ⟨σ, hσ, rfl⟩
    have hk : stabilizer_of_coloring k σ := fun a ha => hσ a (le_sup_left (a := k) ha)
    have sigma_zeta_eq : σ (C.ζ M) = C.ζ M :=
      hσ _ (le_sup_right (a := k) (IntermediateField.mem_adjoin_simple_self ℚ (C.ζ M)))
    obtain ⟨γ, hγ, u, -, -, embed_extended_into_augmented⟩ := existence_of_galois_stable_solution C opaque_X_property_from_group_data hM h3 hk sigma_zeta_eq
    have hex : ∃ γ' ∈ D.tag_of 3, (Int.castRingHom (ZMod M)).mapMatrix γ'.1 = (Int.castRingHom (ZMod M)).mapMatrix γ.1 :=
      ⟨γ, hγ, rfl⟩
    refine ⟨(Int.castRingHom (ZMod M)).mapMatrix γ.1, ?_⟩
    simp only [g, dif_pos hex]
    rw [ratio_independent_of_gamma C hM h3 hy hex.choose_spec.1 hγ (mod_congruence_iff_map_eq.2 hex.choose_spec.2) i j, ratio_eq_under_proportionality embed_extended_into_augmented i j, map_div₀]
  have fiber_count_indexed : Countable k'.toSubfield := (Module.finBasis ℚ k').equivFun.injective.countable
  have halg := (matrix_quadratic_form_bounds.F.main_implication_4_2 matrix_quadratic_form_bounds.F.countable_subfield_automorphism_extension_main k'.toSubfield fiber_count_indexed).2.1 _ ((Set.finite_range g).countable.mono h_stability)
  have hint : IsIntegral k' (C.θ M y i / C.θ M y j) := IsAlgebraic.isIntegral halg
  exact isIntegral_trans _ hint

theorem existence_of_finite_dim_field_with_congruence {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) {k : filtration_structure_filtration_weight_decomposition} {y : vec_2 D.n ℝ} (opaque_X_property_from_group_data : C.monotone_predicate_le k y) {M : ℕ} (hM : 0 < M) :
    ∃ E : filtration_structure_filtration_weight_decomposition, FiniteDimensional ℚ E ∧ ∀ σ u, stabilizer_of_coloring E σ → C.is_Galois_equivariant_pair σ y y u → congruent_mod_n M (u M) 1 := by
  have hM' : 0 < 3 * M := by omega
  have h3 : 3 ∣ 3 * M := dvd_mul_right 3 M
  have hy := opaque_X_property_from_group_data.1
  set S : Set ℂ := insert (C.ζ (3 * M)) (Set.range fun nat_log_eval : Fin (C.r (3 * M)) × Fin (C.r (3 * M)) =>
    C.θ (3 * M) y nat_log_eval.1 / C.θ (3 * M) y nat_log_eval.2) with hS
  haveI : Finite S := ((Set.finite_range _).insert _).to_subtype
  refine ⟨IntermediateField.adjoin ℚ S, IntermediateField.finiteDimensional_adjoin ?_, fun σ u hE hu => ?_⟩
  · rintro x (rfl | ⟨nat_log_eval, rfl⟩)
    · exact (C.base _ hM' h3).2.isIntegral
    · exact ratio_is_integral_over_Q C opaque_X_property_from_group_data hM' h3 nat_log_eval.1 nat_log_eval.2
  · have hζ : σ (C.ζ (3 * M)) = C.ζ (3 * M) := hE _ (IntermediateField.subset_adjoin ℚ S (Set.mem_insert _ _))
    have hr : ∀ i j, σ (C.θ (3 * M) y i / C.θ (3 * M) y j) = C.θ (3 * M) y i / C.θ (3 * M) y j := fun i j =>
      hE _ (IntermediateField.subset_adjoin ℚ S (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩))
    obtain ⟨y', u', hm, hc⟩ := (C.ex _ σ hM' h3 hζ).1 y hy
    have hconj := (C.ex _ σ hM' h3 hζ).2 y y' u' hm hc
    have hp : matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (C.θ (3 * M) y) (C.θ (3 * M) y') := relation_transitive_galois_descent_and_valuation_bounds (proportionality_preserved_by_galois _ σ hr) hconj.2.2
    obtain ⟨γ, hγ, rfl⟩ := ((C.base _ hM' h3).1.sep y hy y' hconj.2.1).1 hp
    have hl := mem_gamma_implies_conditions hγ
    have h_gamma_mem : γ ∈ D.tag_of 3 := conditions_implies_mem_gamma hl.1 (congruent_divisor h3 hl.2)
    have hb : C.is_Galois_equivariant_pair (RingEquiv.refl ℂ) (multiplicative_action_instance γ y) y (fun _ => (γ⁻¹ : gl_int D.n).1) :=
      (C.one _ hconj.2.1 y _).2 ⟨γ⁻¹, inv_mem h_gamma_mem, by rw [← action_composition_galois_descent_and_valuation_bounds, inv_mul_cancel, unit_action_identity],
        fun N _ i j => by simp⟩
    have hmm := C.mul σ (RingEquiv.refl ℂ) y (multiplicative_action_instance γ y) y u' _ hm hb
    rw [show σ.trans (RingEquiv.refl ℂ) = σ from RingEquiv.ext fun _ => rfl] at hmm
    have e1 : congruent_mod_n M (u M) ((γ⁻¹ : gl_int D.n).1 * u' M) := unique_integer_sequence_mod_N C hu hmm hM
    have e2 : congruent_mod_n M (γ⁻¹ : gl_int D.n).1 1 := congruent_divisor (dvd_mul_left M 3) (mem_gamma_implies_conditions (inv_mem hγ)).2
    have g_inverse_lipschitz : congruent_mod_n M (u' M) 1 := by
      have w := (C.wf σ y (multiplicative_action_instance γ y) u' hm).2.2.2.1 M (3 * M) hM' (dvd_mul_left M 3)
      rw [mod_congruence_iff_map_eq] at w ⊢
      rw [w]
      exact mod_congruence_iff_map_eq.1 (congruent_divisor (dvd_mul_left M 3) hc)
    rw [mod_congruence_iff_map_eq] at e1 ⊢
    rw [e1, map_mul, mod_congruence_iff_map_eq.1 e2, mod_congruence_iff_map_eq.1 g_inverse_lipschitz, map_one, one_mul]

theorem main_corollary_chain_result : exists_torsion_bound := fun _ C _ _ opaque_X_property_from_group_data _ hM =>
  ⟨fun _ _ _ hu hu' => unique_integer_sequence_mod_N C hu hu' hM, existence_of_finite_dim_field_with_congruence C opaque_X_property_from_group_data hM⟩

end almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit
