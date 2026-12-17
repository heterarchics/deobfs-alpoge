import Proofs.p_adic_approximation
import Proofs.padic_integral_centralizer
import Proofs.scalar_mul_congruence
import Proofs.exp_conjugation_automorphism

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.padic_centralizer_bound
open Matrix L
open frobenius_lift_framework (is_clearable_by_scaling)
open W (integrality_conditions_main irreducibility_and_nonzero)
section
variable {n : ℕ} {L : structure_alt_jac n} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {g z : sq_matrix n R}
theorem map_ad_map (x : vec_2 n R) : (ad L R x).map f = ad L S (f ∘ x) := by
  ext p q; simp [ad, Matrix.sum_apply]
theorem matrix_vec_mul_map_commutes {a b : Type} [Fintype b] (g : Matrix a b R) (x : b → R) : f ∘ (g *ᵥ x) = g.map f *ᵥ (f ∘ x) :=
  funext fun i => f.map_mulVec g x i
theorem ad_single_eq_basis (i : Fin n) : ad L R (Pi.single i 1) = (L.c i).map Int.cast := by simp [ad, Pi.single_apply, ite_smul]
theorem ad_intertwining_map (h : parabolic_automorphism_structure L g) : parabolic_automorphism_structure L (g.map f) := fun x => by
  have e : ∀ i, g.map f * ad_linear_map_simultaneous_diagonalization_lie L S (Pi.single i 1) = ad_linear_map_simultaneous_diagonalization_lie L S (g.map f *ᵥ Pi.single i 1) * g.map f := fun i => by
    have := congrArg (·.map f) (h (Pi.single i 1))
    simp only [Matrix.map_mul, map_ad_map, matrix_vec_mul_map_commutes] at this
    rwa [show f ∘ Pi.single i 1 = (Pi.single i 1 : vec_2 n S) from funext fun k => by simp [Pi.single_apply]] at this
  rw [ad_eq_linear_map, ad_eq_linear_map, pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
theorem of_commute_condition (i : Function.Injective f) (h : parabolic_automorphism_structure L (g.map f)) : parabolic_automorphism_structure L g := fun x => map_injective i (by
  simp only [Matrix.map_mul, map_ad_map, matrix_vec_mul_map_commutes]; exact h _)
theorem centralizer_iff_commutes_with_coefficients : (∀ x, z * ad L R x = ad L R x * z) ↔ ∀ i, z * (L.c i).map Int.cast = (L.c i).map Int.cast * z :=
  ⟨fun h i => by rw [← ad_single_eq_basis]; exact h _, fun h x => by
    simp only [ad, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, h]⟩
theorem derivation_extension_composed (h : ∀ x, z * ad L R x = ad L R x * z) : ∀ x, z.map f * ad L S x = ad L S x * z.map f := centralizer_iff_commutes_with_coefficients.2 fun i => by
  rw [show (L.c i).map (Int.cast : ℤ → S) = ((L.c i).map Int.cast).map f from Matrix.ext fun _ _ => (map_intCast f _).symm,
    ← Matrix.map_mul, centralizer_iff_commutes_with_coefficients.1 h, Matrix.map_mul]
theorem central_element_scales_ad (h : ∀ x, z * ad L R x = ad L R x * z) (a : vec_2 n R) : ad L R (z *ᵥ a) = z * ad L R a := matrix_bilinear_form_injective fun u y => by
  rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_mulVec, ← h y, ← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie y a, mulVec_neg, neg_neg, mulVec_mulVec]
theorem central_element_commutes_with (h : ∀ x, z * ad L R x = ad L R x * z) : zᵀ * transpose_relation L R = transpose_relation L R * z := matrix_bilinear_form_injective fun u y => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, ad_trace_bilinear_form, ad_trace_bilinear_form, central_element_scales_ad h, central_element_scales_ad h, h, mul_assoc]
end
section
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] {v : Val K} {r s b : ℝ} {g k : GL (Fin n) K} {ι κ : Type}
theorem group_G_membership : g ∈ G L K ↔ parabolic_automorphism_structure L g.1 ∧ ∀ z ∈ exists_commute L K, z * g.1 = g.1 * z :=
  ⟨fun h => ⟨((Submonoid.mem_units_iff _ _).1 h.1).1, ((Submonoid.mem_units_iff _ _).1 h.2).1⟩, fun h =>
    ⟨(Submonoid.mem_units_iff _ _).2 ⟨h.1, h.1.action_preserves_membership g.mul_inv⟩, (Submonoid.mem_units_iff _ _).2
      ⟨h.2, fun z a => Commute.units_inv_right (h.2 z a)⟩⟩⟩
theorem valuation_rank_monotone {A : Matrix ι κ K} (a : lifting_condition_integrality_embedding_bounded v r A) (h : r ≤ s) : lifting_condition_integrality_embedding_bounded v s A := fun i j => (a i j).trans h
theorem valuation_rank_negation {A : Matrix ι κ K} (a : lifting_condition_integrality_embedding_bounded v r A) : lifting_condition_integrality_embedding_bounded v r (-A) := fun i j => (v.ν.map_neg _).trans_le (a i j)
theorem valuation_solve_linear_system [Finite κ] {A : sq_matrix n K} {X Y : Matrix (Fin n) κ K} (a : lifting_condition_integrality_embedding_bounded v r (A - 1)) (height_zero_real : 0 ≤ r) (r1 : r < 1) (e : A * X = Y)
    (y : lifting_condition_integrality_embedding_bounded v s Y) : lifting_condition_integrality_embedding_bounded v s X := fun i j => by
  haveI : Nonempty (Fin n × κ) := ⟨(i, j)⟩
  obtain ⟨⟨p, q⟩, m⟩ := Finite.exists_max fun x : Fin n × κ => v.ν (X x.1 x.2)
  have o := v.ν.nonneg (X p q)
  have t : lifting_condition_integrality_embedding_bounded v (max s (r * v.ν (X p q))) (Y + -((A - 1) * X)) := (valuation_rank_monotone y le_sup_left).add
    (valuation_rank_negation (valuation_rank_monotone (a.mul (fun i j => m (i, j)) height_zero_real o) le_sup_right))
  rw [Matrix.sub_mul, Matrix.one_mul, e, neg_sub, add_sub_cancel] at t
  exact (m (i, j)).trans ((le_max_iff.1 (t p q)).elim id fun c => le_trans (by nlinarith) ((v.ν.nonneg _).trans (y i j)))
theorem mem_implies_mem_G (h : k ∈ bounded_kernel_set L v r) : k ∈ G L K := h.1
theorem mem_implies_valuation_one (h : k ∈ bounded_kernel_set L v r) : shift_le_out v 1 k := ⟨((Submonoid.mem_units_iff _ _).1 h.2).1.1, ((Submonoid.mem_units_iff _ _).1 h.2).2.1⟩
theorem mem_implies_valuation_k_minus_one (h : k ∈ bounded_kernel_set L v r) (height_zero_real : 0 ≤ r) : lifting_condition_integrality_embedding_bounded v r (k.1 - 1) :=
  valuation_rank_monotone ((Submonoid.mem_units_iff _ _).1 h.2).1.2 (abs_of_nonneg height_zero_real).le
theorem valuation_bound_implies_mem {A : sq_matrix n K} (p : lifting_condition_integrality_embedding_bounded v r (A - 1)) (r1 : r ≤ 1) : lifting_condition_integrality_embedding_bounded v 1 A := by simpa using (valuation_rank_monotone p r1).add identity_matrix_degree_zero
theorem is_relation_secondary_result (height_zero_real : 0 ≤ r) (r1 : r ≤ 1) (a : k ∈ G L K) (p : lifting_condition_integrality_embedding_bounded v r (k.1 - 1)) (q : lifting_condition_integrality_embedding_bounded v 1 k⁻¹.1) : k ∈ bounded_kernel_set L v r :=
  ⟨a, (Submonoid.mem_units_iff _ _).2 ⟨⟨valuation_bound_implies_mem p r1, valuation_rank_monotone p (le_abs_self r)⟩, q, by
    have := q.mul (valuation_rank_negation p) one_pos.le height_zero_real
    rw [neg_sub, mul_sub, mul_one, k.inv_mul, one_mul] at this
    exact valuation_rank_monotone this (le_abs_self r)⟩⟩
theorem filtration_monotone_in_rank (height_zero_real : 0 ≤ r) (h : r ≤ s) (s1 : s ≤ 1) : bounded_kernel_set L v r ≤ bounded_kernel_set L v s := fun _ a =>
  is_relation_secondary_result (height_zero_real.trans h) s1 (mem_implies_mem_G a) (valuation_rank_monotone (mem_implies_valuation_k_minus_one a height_zero_real) h) (mem_implies_valuation_one a).2
theorem conjugate_in_level_set (a : g ∈ G L K) (p : shift_le_out v b g) (index_three : 0 ≤ b) (h : k ∈ bounded_kernel_set L v r) (height_zero_real : 0 ≤ r) (e : b * r * b ≤ s) (s1 : s ≤ 1) :
    g⁻¹ * k * g ∈ bounded_kernel_set L v s := by
  have t : ∀ k ∈ bounded_kernel_set L v r, lifting_condition_integrality_embedding_bounded v s ((g⁻¹ * k * g).1 - 1) := fun k h => by
    have := (p.2.mul (mem_implies_valuation_k_minus_one h height_zero_real) index_three height_zero_real).mul p.1 (mul_nonneg index_three height_zero_real) index_three
    rw [mul_sub, sub_mul, mul_one, g.inv_mul] at this
    exact valuation_rank_monotone this e
  refine is_relation_secondary_result (le_trans (by positivity) e) s1 (mul_mem (mul_mem (inv_mem a) (mem_implies_mem_G h)) a) (t k h) ?_
  rw [show (g⁻¹ * k * g)⁻¹ = g⁻¹ * k⁻¹ * g by group]
  exact valuation_bound_implies_mem (t _ (inv_mem h)) s1
theorem mul_closed_in (p : shift_le_out v r g) (q : shift_le_out v s k) (height_zero_real : 0 ≤ r) (s0 : 0 ≤ s) : shift_le_out v (r * s) (g * k) :=
  ⟨p.1.mul q.1 height_zero_real s0, mul_comm s r ▸ q.2.mul p.2 s0 height_zero_real⟩
theorem inv_closed_in (p : shift_le_out v r g) : shift_le_out v r g⁻¹ := ⟨p.2, p.1⟩
variable [CharZero K]
theorem commutativity_in_padic_centralizer_bound {J : vec_2 n ℝ} (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) {a c : sq_matrix n K} (p : a ∈ exists_commute L K) (q : c ∈ exists_commute L K) : a * c = c * a :=
  ((isUnit_iff_isUnit_det _).2 (M_nonsingular left_kernel_of_one_minus_eps).isUnit).mul_left_cancel (by
    rw [← central_element_commutes_with (z := a * c) fun x => by rw [mul_assoc, q, ← mul_assoc, p, mul_assoc], transpose_mul, mul_assoc, central_element_commutes_with p,
      ← mul_assoc, central_element_commutes_with q, mul_assoc])
theorem G_map_ring_hom {g : algebraic_group_decomposition n} (h : g ∈ G L ℚ) : GeneralLinearGroup.map (Rat.castHom K) g ∈ G L K :=
  group_G_membership.2 ⟨ad_intertwining_map _ (group_G_membership.1 h).1, fun z a => Matrix.ext fun i j => sub_eq_zero.1 <| (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by
    have u : ∀ (q : ℚ) x, φ (q * x) = q * φ x := fun q x => by rw [← Rat.smul_def, map_smul, smul_eq_mul]
    have p : ∀ A : sq_matrix n ℚ, (A.map (Rat.castHom K) * z).map φ = A * z.map φ ∧ (z * A.map (Rat.castHom K)).map φ = z.map φ * A := fun A =>
      ⟨Matrix.ext fun i j => by simp [mul_apply, u], Matrix.ext fun i j => by simp [mul_apply, mul_comm (z _ _), mul_comm (φ _), u]⟩
    have := (group_G_membership.1 h).2 (z.map φ) fun x => by rw [← (p _).1, ← (p _).2, map_ad_map, a]
    rw [← (p _).1, ← (p _).2] at this
    rw [map_sub]
    exact sub_eq_zero.2 (congrFun₂ this i j)⟩
end
theorem norm_bound_matrix_cast {ι κ : Type} {l : ℕ} [Fact l.Prime] (c : ℚ) (B : Matrix ι κ ℤ) :
    lifting_condition_integrality_embedding_bounded (p_adic_val l) ‖(c : ℚ_[l])‖ ((c • B.map Int.cast : Matrix ι κ ℚ).map (Rat.castHom _)) := fun i j => by
  change ‖((c * (B i j : ℚ) : ℚ) : ℚ_[l])‖ ≤ _
  rw [Rat.cast_mul, norm_mul, Rat.cast_intCast]
  exact mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one _)
theorem bilinear_intertwine_iff_adjoint {ι κ : Type} {A : Matrix ι κ ℚ} (c : ℚ) (c0 : c ≠ 0) {r : e7_structure → ℝ} (e : ∀ l : e7_structure, ‖(c : ℚ_[l])‖ = r l) :
    (∀ l : e7_structure, lifting_condition_integrality_embedding_bounded (p_adic_val l) (r l) (A.map (Rat.castHom _))) ↔ ∃ B : Matrix ι κ ℤ, c • B.map Int.cast = A := by
  refine ⟨fun h => ⟨fun i j => (A i j / c).num, Matrix.ext fun i j => ?_⟩, fun ⟨B, h⟩ l => h ▸ e l ▸ norm_bound_matrix_cast c B⟩
  have : (A i j / c).den = 1 := Nat.eq_one_iff_not_exists_prime_dvd.2 fun p a => a.coprime_iff_not_dvd.1
    (@p_adic_unit_denominator_coprime p ⟨a⟩ _ (by
      rw [Rat.cast_div, norm_div]; exact div_le_one_of_le₀ ((h ⟨p, a⟩ i j).trans_eq (e ⟨p, a⟩).symm) (norm_nonneg _)))
  change c * ((A i j / c).num : ℚ) = _
  rw [(Rat.den_eq_one_iff _).1 this, mul_div_cancel₀ _ c0]
section
variable {n : ℕ} {g : algebraic_group_decomposition n} {M : ℕ}
theorem map_subst_commutes {K : Type} [Field K] [CharZero K] (A : sq_matrix n ℚ) : A.map (Rat.castHom K) - 1 = (A - 1).map (Rat.castHom K) := by
  have := (Rat.castHom K).mapMatrix.map_sub A 1
  rw [map_one] at this
  exact this.symm
theorem membership_char_q_scaled (m : 0 < M) : (∀ l : e7_structure, shift_le_out (p_adic_val l) ‖(M : ℚ_[l])‖⁻¹ (shifted_finsupp_construction l g)) ↔ is_clearable_by_scaling M g.1 := by
  have m0 : (M : ℚ) ≠ 0 := by positivity
  have t := fun A : sq_matrix n ℚ => bilinear_intertwine_iff_adjoint (A := A) (M : ℚ)⁻¹ (inv_ne_zero m0) (r := fun l => ‖(M : ℚ_[l])‖⁻¹) fun l => by simp
  simp only [inv_smul_eq_iff₀ m0] at t
  refine (forall_and.trans ((t g.1).and (t g⁻¹.1))).trans ?_
  rw [is_clearable_by_scaling, ← coe_units_inv]
  exact ⟨fun ⟨⟨A, a⟩, B, b⟩ => ⟨m, ((isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero, A, B, a, b⟩, fun ⟨_, _, A, B, a, b⟩ => ⟨⟨A, a⟩, B, b⟩⟩
theorem exists_integral_bound (g : algebraic_group_decomposition n) : ∃ N, is_clearable_by_scaling N g.1 := by
  have e : ∀ (z : sq_matrix n ℚ) (k : ℕ), frobenius_lift_framework.map_int_to_rat ((k : ℤ) • z.num) = ((k * z.den : ℕ) : ℚ) • z := fun z k => Matrix.ext fun i j => by
    have d : (z.den : ℚ) ≠ 0 := by exact_mod_cast z.den_ne_zero
    rw [Matrix.smul_apply, ← z.num_div_den, smul_eq_mul, Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ d]
    exact (Int.cast_mul _ _).trans (by rw [Int.cast_natCast])
  exact ⟨_, Nat.pos_of_ne_zero (mul_ne_zero g.1⁻¹.den_ne_zero g.1.den_ne_zero), ((isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero,
    _, _, e _ _, mul_comm g.1.den _ ▸ e _ _⟩
theorem coprime_norm_bound {q l : ℕ} [Fact l.Prime] {α : sq_matrix n ℚ} (h : frobenius_lift_framework.Eqv q M α 1) (c : l.Coprime q) :
    lifting_condition_integrality_embedding_bounded (p_adic_val l) ‖(M : ℚ_[l])‖ (α.map (Rat.castHom _) - 1) := by
  obtain ⟨j, A, e⟩ := h
  have q0 : (q : ℚ) ^ j ≠ 0 := pow_ne_zero _ (by rintro h; simp [Nat.cast_eq_zero.1 h, (Fact.out : l.Prime).ne_one] at c)
  rw [map_subst_commutes, (eq_inv_smul_iff₀ q0).2 e, smul_smul]
  exact valuation_rank_monotone (norm_bound_matrix_cast _ A) (by simp [Padic.norm_natCast_eq_one_iff.2 c])
theorem matrix_product_composition_filtered_ring_approximation {a b c : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) (β : Matrix (Fin b) (Fin c) ℚ) (x : vec_2 c ℝ) :
    integrality_conditions_main (α * β) x = integrality_conditions_main α (integrality_conditions_main β x) := (congrArg (· *ᵥ x) (rat_det_mul α β)).trans (mulVec_mulVec _ _ _).symm
theorem identity_matrix_action_padic_centralizer_bound (x : vec_2 n ℝ) : integrality_conditions_main 1 x = x := (congrArg (· *ᵥ x) coe_matrix_one).trans (one_mulVec x)
theorem action_eq_scalar_map (γ : gl_int n) (x : vec_2 n ℝ) : integrality_conditions_main (parameterized_level_map γ).1 x = multiplicative_action_instance γ x := congrArg (· *ᵥ x) (Matrix.ext fun _ _ => Rat.cast_intCast _)
end
variable {D : data_bundle_almost_complex_lattice_automorphic} {g : algebraic_group_decomposition D.n} {M : ℕ}
theorem prime_norm_implies_rational_membership (p : ℕ) [Fact p.Prime] (two_pow_le_ack_three : 3 ≤ p) (h : parabolic_automorphism_structure D.L g.1) (a : lifting_condition_integrality_embedding_bounded (p_adic_val p) ‖(p : ℚ_[p])‖ ((shifted_finsupp_construction p g).1 - 1)) : g ∈ G D.L ℚ := by
  have c : ∀ z, z ∈ Subalgebra.centralizer ℚ (Set.range (ad D.L ℚ)) ↔ z ∈ exists_commute D.L ℚ := fun z =>
    ⟨fun a x => (a _ ⟨x, rfl⟩).symm, fun a _ ⟨x, e⟩ => e ▸ (a x).symm⟩
  refine group_G_membership.2 ⟨h, fun z m => ((Units.mul_inv_eq_iff_eq_mul g).1 (semitriviality_mod_p (fun a p b q => commutativity_in_padic_centralizer_bound D.mem ((c a).1 p) ((c b).1 q))
    (fun z m o => ?_) (fun z m => (c _).2 fun x => ?_) two_pow_le_ack_three p_adic_integrality_implies_integer_divisibility (fun i j => ?_)
    (valuation_solve_linear_system a (norm_nonneg _) Padic.norm_p_lt_one (shifted_finsupp_construction p g).mul_inv identity_matrix_degree_zero) z ((c z).2 m))).symm⟩
  · have u := derivation_extension_composed (Rat.castHom ℝ) ((c z).1 m)
    have := zero_from_trace_condition D.mem.2 (z := z.map (Rat.castHom ℝ)) (by
      rw [mul_neg, neg_mul, ← mul_assoc, central_element_commutes_with u, mul_assoc, mul_assoc,
        ((Commute.one_right _).add_right ((Commute.pow_right (u _) 2).smul_right _)).eq])
      fun e => o (Matrix.ext fun i j => Rat.cast_eq_zero.1 (congrFun₂ e i j))
    rw [← Matrix.map_mul, show ((z * z).map (Rat.castHom ℝ)).trace = ((z * z).trace : ℚ) by simp [trace]] at this
    exact_mod_cast this
  · rw [← one_mulVec x, ← g.mul_inv, ← mulVec_mulVec, h.ad_linear_expansion g.mul_inv]
    simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [← mul_assoc z, (c z).1 m, mul_assoc]
  · have := a i j
    change ‖(((p : ℚ)⁻¹ * (g.1 - 1) i j : ℚ) : ℚ_[p])‖ ≤ 1
    rw [Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, norm_mul, norm_inv]
    exact inv_mul_le_one_of_le₀ ((congrArg norm (congrFun₂ (map_subst_commutes g.1) i j)).symm.trans_le this) (norm_nonneg _)
theorem homomorphism_on_domain (h : parabolic_automorphism_structure D.L g.1) {x} (a : x ∈ D.X) (b : integrality_conditions_main g.1 x ∈ D.X) : D.Hom D g.1 := ⟨h, fun y c => by
  rw [data_bundle_almost_complex_lattice_automorphic.X, affine_set, connectedComponentIn_eq b]
  exact (isPreconnected_connectedComponentIn.image (integrality_conditions_main g.1) (continuous_const.matrix_mulVec
    continuous_id).continuousOn).subset_connectedComponentIn (F := special_mu_set D.L) ⟨x, a, rfl⟩ (Set.image_subset_iff.2 fun z m =>
      (ad_intertwining_map (Rat.castHom ℝ) h).special_mu_set (GeneralLinearGroup.map (Rat.castHom ℝ) g).mul_inv (connectedComponentIn_subset _ _ m)) ⟨y, c, rfl⟩⟩
theorem mem_Q_iff_mem_G_and_hom : g ∈ Q D ↔ g ∈ G D.L ℚ ∧ D.Hom D g.1 := and_congr_right' ⟨fun h => by
  have o : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  induction h using Subgroup.closure_induction with
  | mem _ h => exact h
  | one => exact ⟨fun x => by simp, fun y a => (congrArg (· ∈ D.X) (identity_matrix_action_padic_centralizer_bound y)).mpr a⟩
  | mul a b _ _ p q => exact ⟨parabolic_automorphism_structure.mul p.1 q.1, fun y c => (congrArg (· ∈ D.X) (matrix_product_composition_filtered_ring_approximation a.1 b.1 y)).mpr (p.2 _ (q.2 y c))⟩
  | inv a _ p => exact homomorphism_on_domain (parabolic_automorphism_structure.action_preserves_membership p.1 a.mul_inv) (p.2 _ o) ((congrArg (· ∈ D.X)
      ((matrix_product_composition_filtered_ring_approximation a⁻¹.1 a.1 _).symm.trans (by rw [a.inv_mul, identity_matrix_action_padic_centralizer_bound]))).mpr o), fun h => Subgroup.subset_closure h⟩
theorem Q_D_action_preserves_X (h : g ∈ Q D) {x} (a : x ∈ D.X) : integrality_conditions_main g.1 x ∈ D.X := (mem_Q_iff_mem_G_and_hom.1 h).2.2 x a
theorem Q_D_maps_to_G_over_Qp (h : g ∈ Q D) (l : ℕ) [Fact l.Prime] : shifted_finsupp_construction l g ∈ G D.L ℚ_[l] := G_map_ring_hom h.1
theorem mem_set_iff_norm_and_coprime (m : 0 < M) (ad_J_is_idempotent_cubed : 3 ∣ M) :
    g ∈ (D.tag_of M).map parameterized_level_map ↔ g ∈ Q D ∧ ∀ l : e7_structure, shifted_finsupp_construction l g ∈ bounded_kernel_set D.L (p_adic_val l) ‖(M : ℚ_[l])‖ := by
  have t := fun A : sq_matrix D.n ℚ => bilinear_intertwine_iff_adjoint (A := A) M (by positivity) (r := fun l => ‖(M : ℚ_[l])‖) fun l => by simp
  have u := fun A : sq_matrix D.n ℚ => bilinear_intertwine_iff_adjoint (A := A) 1 one_ne_zero (r := fun _ => 1) fun l => by simp
  have w : ∀ γ : gl_int D.n, congruent_mod_n M γ.1 1 ↔ ∀ l : e7_structure, lifting_condition_integrality_embedding_bounded (p_adic_val l) ‖(M : ℚ_[l])‖ ((shifted_finsupp_construction l (parameterized_level_map γ)).1 - 1) := fun γ => by
    refine Iff.trans ?_ ((t ((parameterized_level_map γ).1 - 1)).symm.trans (forall_congr' fun l => by rw [← map_subst_commutes]; rfl))
    have e : ∀ i j, ((parameterized_level_map γ).1 - 1) i j = ((γ.1 - 1) i j : ℤ) := fun i j => by
      simp only [Matrix.sub_apply, one_apply]; push_cast; rfl
    refine ⟨fun h => ?_, fun ⟨B, h⟩ i j => ⟨B i j, ?_⟩⟩
    · choose B h using h
      exact ⟨of B, Matrix.ext fun i j => by simp [e, h]⟩
    · exact_mod_cast (show (M : ℚ) * (B i j : ℚ) = _ from (congrFun₂ h i j).trans (e i j)).symm
  refine ⟨?_, fun ⟨a, b⟩ => ?_⟩
  · rintro ⟨γ, h, rfl⟩
    obtain ⟨a, b⟩ := ((field_property_instance D M).1 γ).1 h
    have q : parameterized_level_map γ ∈ Q D := mem_Q_iff_mem_G_and_hom.2 ⟨prime_norm_implies_rational_membership 3 le_rfl (ad_int_equivariance a) (valuation_rank_monotone ((w γ).1 b ⟨3, Nat.prime_three⟩) (padic_norm_monotone_under_divisibility ad_J_is_idempotent_cubed)), ((field_property_instance D M).2 γ a).2.2⟩
    exact ⟨q, fun l => is_relation_secondary_result (norm_nonneg _) (bounded_by_G_intro M) (Q_D_maps_to_G_over_Qp q l) ((w γ).1 b l) ((u (parameterized_level_map γ⁻¹).1).2 ⟨_, one_smul _ _⟩ l)⟩
  · obtain ⟨A, p⟩ := (u g.1).1 fun l => (mem_implies_valuation_one (b l)).1
    obtain ⟨B, q⟩ := (u g⁻¹.1).1 fun l => (mem_implies_valuation_one (b l)).2
    rw [one_smul] at p q
    have e : A * B = 1 := map_injective (Int.cast_injective (α := ℚ)) ((Matrix.map_mul (f := Int.castRingHom ℚ)).trans
      ((congrArg₂ _ p q).trans (g.mul_inv.trans (Matrix.map_one _ Int.cast_zero Int.cast_one).symm)))
    obtain ⟨γ, rfl⟩ : ∃ γ, parameterized_level_map γ = g := ⟨⟨A, B, e, mul_eq_one_comm.1 e⟩, Units.ext p⟩
    refine ⟨γ, Subgroup.subset_closure ⟨⟨of_commute_condition (Int.castRingHom ℚ) Int.cast_injective (mem_Q_iff_mem_G_and_hom.1 a).2.1, Set.Subset.antisymm
      (Set.image_subset_iff.2 fun y c => ?_) fun y c => ⟨_, Q_D_action_preserves_X (inv_mem a) c, ?_⟩⟩, (w γ).2 fun l => mem_implies_valuation_k_minus_one (b l) (norm_nonneg _)⟩, rfl⟩
    · exact (action_eq_scalar_map γ y ▸ Q_D_action_preserves_X a c :)
    · rw [← action_eq_scalar_map, ← matrix_product_composition_filtered_ring_approximation, Units.mul_inv, identity_matrix_action_padic_centralizer_bound]
theorem exists_g_eq_alpha (p : ℕ) [Fact p.Prime] (two_pow_le_ack_three : 3 ≤ p) {q : ℕ} {α : sq_matrix D.n ℚ} (h : D.Hom D α) (c : p.Coprime q) (d : p ∣ M)
    (e : frobenius_lift_framework.Eqv q M α 1) : ∃ g ∈ Q D, g.1 = α := by
  have a := valuation_rank_monotone (coprime_norm_bound e c) (padic_norm_monotone_under_divisibility d)
  obtain ⟨g, rfl⟩ : IsUnit α := (isUnit_iff_isUnit_det _).2 <| Ne.isUnit fun o => by
    obtain ⟨x, x0, hx⟩ := exists_mulVec_eq_zero_iff.2 o
    refine x0 (funext fun i => (Rat.cast_eq_zero (α := ℚ_[p])).1 (norm_le_zero_iff.1 (valuation_solve_linear_system (X := fun i (_ : Unit) => (x i : ℚ_[p])) (Y := 0) a
      (norm_nonneg _) Padic.norm_p_lt_one (Matrix.ext fun i _ => ?_) (fun _ _ => (p_adic_val p).ν.map_zero.le) i ())))
    exact ((Rat.castHom ℚ_[p]).map_mulVec α x i).symm.trans (by simp [hx])
  exact ⟨g, mem_Q_iff_mem_G_and_hom.2 ⟨prime_norm_implies_rational_membership p two_pow_le_ack_three h.1 a, h⟩, rfl⟩
theorem q_properties_instance : q_properties := fun _ => ⟨fun g h => ⟨fun _ => G_map_ring_hom h, mem_Q_iff_mem_G_and_hom.trans ⟨fun a => ⟨(rank_of_isUnit _ g.isUnit).trans (Fintype.card_fin _),
  rfl, a.2⟩, fun a => ⟨h, a.2.2⟩⟩, fun ⟨_, a, b⟩ => mem_Q_iff_mem_G_and_hom.2 ⟨h, homomorphism_on_domain (group_G_membership.1 h).1 a b⟩⟩, fun _ _ m => ⟨membership_char_q_scaled m, mem_set_iff_norm_and_coprime m⟩,
  fun _ _ h c => exists_g_eq_alpha 3 le_rfl h c.symm dvd_rfl⟩
theorem implies_E (h : irreducibility_and_nonzero D) : E.is_constructible_curve D := fun a p => by
  let U : nat_le_mul_class D.n := ⟨⟨⟨{a | ∀ y ∈ D.X, ad D.L ℝ y *ᵥ int_to_rat_coe a = 0}, fun p q y c => by rw [coe_add_2, mulVec_add, p y c, q y c, add_zero]⟩,
    fun y _ => by rw [show int_to_rat_coe 0 = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]⟩, fun c a p y d => by
      rw [show int_to_rat_coe (c • a) = (c : ℝ) • int_to_rat_coe a from funext fun _ => Rat.cast_mul _ _, mulVec_smul, p y d, smul_zero]⟩
  refine (h.2 U fun x a p y c => ?_).elim (fun e => e.le p) fun e => absurd (ad_trivial_kernel D.mem (matrix_bilinear_form_injective fun u x => ?_)) h.1
  · have := derivation_vanishes_via_etale (ad D.L ℝ (int_to_rat_coe x)) ((ad D.L ℝ (int_to_rat_coe a)).mulVecLin ∘ₗ (mulVecBilin ℝ ℝ).flip y) fun t => by
      rw [← ad_smul_linear_bilinear_symplectic_bounds]; exact (ad_antisymmetric_simultaneous_diagonalization_lie _ _).trans (neg_eq_zero.2 (p _ (exp_ad_preserves_set _ c)))
    replace this : ad D.L ℝ (ad D.L ℝ (int_to_rat_coe x) *ᵥ y) *ᵥ int_to_rat_coe a = 0 := (ad_antisymmetric_simultaneous_diagonalization_lie _ _).trans (neg_eq_zero.2 this)
    rwa [ad_antisymmetry_lie_algebra_adjoint_properties, sub_mulVec, ← mulVec_mulVec, p y c, mulVec_zero, zero_sub, neg_eq_zero, ← mulVec_mulVec, ad_real_mulVec_coe] at this
  · rw [ad_real_span_closure (W := ⊥) (U := ⊤) (fun x m => e.ge m _ (mem_connectedComponentIn D.mem)) x mem_real_span_top, zero_mulVec]
abbrev centralizer_submonoid (D : data_bundle_almost_complex_lattice_automorphic) (M : ℕ) (l : ℕ) [Fact l.Prime] := bounded_kernel_set D.L (p_adic_val l) ‖(M : ℚ_[l])‖
section
variable {N l : ℕ} [Fact l.Prime] {g k : degree_bound_transfer D.n l}
theorem local_subgroup_monotone_divisibility (h : M ∣ N) : centralizer_submonoid D N l ≤ centralizer_submonoid D M l := filtration_monotone_in_rank (norm_nonneg _) (padic_norm_monotone_under_divisibility h) (bounded_by_G_intro M)
theorem conjugate_in_smaller_subgroup (n : 0 < N) (a : g ∈ G D.L ℚ_[l]) (p : shift_le_out (p_adic_val l) ‖(N : ℚ_[l])‖⁻¹ g) (h : k ∈ centralizer_submonoid D (M * N ^ 2) l) :
    g⁻¹ * k * g ∈ centralizer_submonoid D M l := conjugate_in_level_set a p (by positivity) h (norm_nonneg _) (by
  have := (sup_valuation_norm_pos (p := l) n).ne'
  rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]; apply le_of_eq; field_simp) (bounded_by_G_intro M)
end
end almost_complex_lattice_automorphic.weight_decomposition_proximity.padic_centralizer_bound
