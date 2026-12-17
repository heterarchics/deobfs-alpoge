import Proofs.witt_vector_projection_2
import Proofs.idempotent_trace_decomposition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integer_matrix_properties.polynomial_bound_lie_element
open Matrix almost_complex_lattice_automorphic.L lie_adjoint_and_bilinear_forms
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : data_bundle_almost_complex_lattice_automorphic} {y : vec_2 D.n ℝ} {U : nat_le_mul_class D.n} {Γ : Subring ℚ}

def abs_ev {K : Type} (T : Matrix ι ι K) : ι × ι → K := fun p => T p.1 p.2
theorem kronecker_vec_mul_identity_integer_matrix_properties {K : Type} [Field K] (A B T : Matrix ι ι K) : (A ⊗ₖ B) *ᵥ abs_ev T = abs_ev (A * T * Bᵀ) := funext fun p => by
  simp only [abs_ev, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, mul_apply, transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem vec_dot_product_equals_trace {K : Type} [Field K] (S T : Matrix ι ι K) : abs_ev Sᵀ ⬝ᵥ abs_ev T = (S * T).trace := by
  simp only [abs_ev, dotProduct, Fintype.sum_prod_type, trace, diag_apply, mul_apply, transpose_apply]
  rw [Finset.sum_comm]
theorem flatten_matrix_injective {K : Type} [Field K] {S T : Matrix ι ι K} (h : abs_ev S = abs_ev T) : S = T := Matrix.ext fun a b => congrFun h (a, b)
theorem mem_V_of_valuation_lt_one {K : Type} [Field K] {Γ : Subring K} {c : K} {x : Matrix ι ι K} (a : c ∈ Γ) (h : x ∈ Γ.matrix) : c • x ∈ Γ.matrix :=
  fun i j => Γ.mul_mem a (h i j)
theorem matvec_mem_S {K : Type} [Field K] {Γ : Subring K} {x : Matrix ι ι K} {v : ι → K} (h : x ∈ Γ.matrix) (a : ∀ j, v j ∈ Γ) (j : ι) :
    (x *ᵥ v) j ∈ Γ := sum_mem fun k _ => Γ.mul_mem (h j k) (a k)
theorem pi_single_rational_in_subring (j k : ι) : (Pi.single j 1 : ι → ℚ) k ∈ Γ := by
  rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]

theorem linear_map_lift {N : ℕ} (h : D.valuation_divisibility_property_bounded_integer_matrix_constructions U N) (u : (N : ℚ)⁻¹ ∈ Γ) : ∃ p ∈ Γ.matrix, good_pair_structure_good_pair_approximation U p (transpose_relation D.L ℚ)⁻¹ := by
  choose b p q using fun j => h.2 (Pi.single j 1)
  have n : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h.1.ne'
  let P : sq_matrix D.n ℚ := of fun i j => (N : ℚ)⁻¹ * b j i
  have e : ∀ z, P *ᵥ z = ∑ j, z j • (N : ℚ)⁻¹ • cast_vec_int_to_rat (b j) := fun z => funext fun i => by
    simp [P, mulVec, dotProduct, cast_vec_int_to_rat, mul_comm]
  have m : ∀ z, P *ᵥ z ∈ U := fun z => e z ▸ sum_mem fun j _ => U.smul_mem _ (U.smul_mem _ (p j))
  have a : ∀ x ∈ U, ∀ z, x ⬝ᵥ transpose_relation D.L ℚ *ᵥ P *ᵥ z = x ⬝ᵥ transpose_relation D.L ℚ *ᵥ z := fun x hx z => by
    rw [dot_product_symmetry, dot_product_symmetry x, e, sum_dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := q j x hx
    rw [sub_dotProduct, sub_eq_zero, smul_dotProduct, show cast_vec_int_to_rat (Pi.single j 1) = Pi.single j 1 from
      funext fun i => by by_cases e : i = j <;> simp [cast_vec_int_to_rat, e], single_dotProduct] at this
    rw [smul_dotProduct, smul_dotProduct, ← this]; simp [n]
  refine ⟨P, fun i j => Γ.mul_mem u (intCast_mem Γ _), m, fun x hx => sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero
    (M_nonsingular D.mem) (funext fun i => ?_)), a, mul_nonsing_inv _ (M_nonsingular D.mem).isUnit⟩
  have : Pi.single i 1 ⬝ᵥ transpose_relation D.L ℚ *ᵥ P *ᵥ x = Pi.single i 1 ⬝ᵥ transpose_relation D.L ℚ *ᵥ x := by
    rw [dot_product_symmetry, ← a _ (m x), dot_product_symmetry, a _ (m _), dot_product_symmetry, a _ hx, dot_product_symmetry]
  rw [single_dotProduct, single_dotProduct, one_mul, one_mul] at this
  rw [mulVec_sub, Pi.sub_apply, this, sub_self]; rfl

def ad_mul_vec_swap_right {K : Type} [Field K] (A B : Matrix ι ι K) : Matrix (ι × ι) (ι × ι) K := A ⊗ₖ 1 - 1 ⊗ₖ Bᵀ
theorem sylvester_operator_vec_identity {K : Type} [Field K] (A B T : Matrix ι ι K) : ad_mul_vec_swap_right A B *ᵥ abs_ev T = abs_ev (A * T - T * B) := by
  rw [ad_mul_vec_swap_right, sub_mulVec, kronecker_vec_mul_identity_integer_matrix_properties, kronecker_vec_mul_identity_integer_matrix_properties]; simp; rfl
theorem vec_action_injective {K : Type} [Field K] {A B : Matrix (ι × ι) (ι × ι) K} (h : ∀ T, A *ᵥ abs_ev T = B *ᵥ abs_ev T) : A = B :=
  toLin'.injective (LinearMap.ext fun v => h (of fun a b => v (a, b)))
theorem flatten_preserves_subtraction {K : Type} [Field K] (S T : Matrix ι ι K) : abs_ev S - abs_ev T = abs_ev (S - T) := rfl
theorem transpose_of_is_of_transposes {K : Type} [Field K] (A B : Matrix ι ι K) : (ad_mul_vec_swap_right A B)ᵀ = ad_mul_vec_swap_right Aᵀ Bᵀ := by
  rw [ad_mul_vec_swap_right, ad_mul_vec_swap_right, transpose_sub, ← kroneckerMap_transpose, ← kroneckerMap_transpose, transpose_one]

structure lie_algebra_data (y : vec_2 D.n ℝ) (U : nat_le_mul_class D.n) (Γ : Subring ℚ) (ρ : vec_2 D.n ℚ →ₗ[ℚ] Matrix ι ι ℚ) : Prop where
  r : ∀ x ∈ U, ∀ z ∈ U, ρ (ad D.L ℚ x *ᵥ z) = ρ x * ρ z - ρ z * ρ x
  q : ∃ Q : Matrix ι ι ℝ, Q.PosDef ∧ ∀ x ∈ real_span_lie U, (block_embed ρ ℝ x)ᵀ * Q = -(Q * block_embed ρ ℝ (left_mult_conjugation D.L y *ᵥ x))
  m : ∀ x ∈ U, (∀ j, x j ∈ Γ) → ρ x ∈ Γ.matrix

theorem unit_factor_two (fx : ∀ c : ℂ, (∀ σ : ℂ ≃+* ℂ, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (field_descent_valuation_3 : F.field_descent_valuation) (t : D.stewart_theorem_identity U y)
    {N : ℕ} (h : D.valuation_divisibility_property_bounded_integer_matrix_constructions U N) (u : (N : ℚ)⁻¹ ∈ Γ) (k : (transpose_relation D.L ℚ)⁻¹ ∈ Γ.matrix)
    (u' : ∀ a : ℕ, a ≤ C_map_subtype_commutes D.n (Fintype.card (ι × ι)) → (a : ℚ)⁻¹ ∈ Γ) {ρ₁ ρ₂ : vec_2 D.n ℚ →ₗ[ℚ] Matrix ι ι ℚ}
    (r₁ : lie_algebra_data y U Γ ρ₁) (r₂ : lie_algebra_data y U Γ ρ₂) : ∃ π : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ, ∀ T, (T ∈ Γ.matrix → π T ∈ Γ.matrix) ∧
      (∀ x ∈ U, π T * ρ₁ x = ρ₂ x * π T) ∧ ∀ ψ, (∀ x ∈ U, ψ * ρ₂ x = ρ₁ x * ψ) → (ψ * π T).trace = (ψ * T).trace := by
  obtain ⟨p, p1, p2⟩ := linear_map_lift h u
  obtain ⟨a, a1, a2⟩ := (le_H_plus_one_times_pi D U y t.1).2.2.1
  obtain ⟨Q₁, q_bracket_bound, h_q_exists_2⟩ := r₁.q
  obtain ⟨Q₂, pm_identity, h_q_prime_prop⟩ := r₂.q
  let X : vec_2 D.n ℚ →ₗ[ℚ] Matrix (ι × ι) (ι × ι) ℚ :=
    { toFun := fun x => ad_mul_vec_swap_right (ρ₂ x) (ρ₁ x)
      map_add' := fun x z => by simp only [ad_mul_vec_swap_right, map_add, add_kronecker, kronecker_add, transpose_add]; abel
      map_smul' := fun c x => by
        simp only [ad_mul_vec_swap_right, map_smul, smul_kronecker, kronecker_smul, transpose_smul, smul_sub, RingHom.id_apply] }
  have idempotent_commutes_with_ad : ∀ x, X x = ad_mul_vec_swap_right (ρ₂ x) (ρ₁ x) := fun _ => rfl
  have neg_twice_imag_part : ∀ x, block_embed X ℝ x = ad_mul_vec_swap_right (block_embed ρ₂ ℝ x) (block_embed ρ₁ ℝ x) := fun x => by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [block_embed, Fintype.linearCombination_apply, Matrix.sum_apply, idempotent_commutes_with_ad, ad_mul_vec_swap_right, Matrix.smul_apply, map_apply,
      Matrix.sub_apply,
      kroneckerMap_apply, transpose_apply, one_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [mul_sub]
  have witt_index_inl : ∀ x, (∀ j, x j ∈ Γ) → X (p *ᵥ x) ∈ Γ.matrix := fun x hx i j =>
    Γ.sub_mem (Γ.mul_mem (r₂.m _ (p2.m x) (matvec_mem_S p1 hx) _ _) (Γ.matrix.one_mem _ _))
      (Γ.mul_mem (Γ.matrix.one_mem _ _) (r₁.m _ (p2.m x) (matvec_mem_S p1 hx) _ _))
  obtain ⟨π, h_valuation_lt_one, h_pi_prop, h_frob_complement⟩ := double_ad_action_sum (X := X) fx t ((field_descent_valuation_3 D U y).2 t).2.1 a1 (fun x e => by
      have := mem_span_iff_ad_zero.1 a2 x e
      rw [ad_antisymmetric_simultaneous_diagonalization_lie, neg_eq_zero, ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, sub_eq_zero] at this
      exact this.symm) p2 (fun x e z f => vec_action_injective fun T => by
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
      simp only [idempotent_commutes_with_ad, sylvester_operator_vec_identity, flatten_preserves_subtraction, r₁.r x e z f, r₂.r x e z f]
      congr 1; noncomm_ring) (pm_identity.kronecker q_bracket_bound.inv) (fun x e => vec_action_injective fun T => by
      have s : Q₁ᵀ = Q₁ := q_bracket_bound.1
      have i : IsUnit Q₁.det := q_bracket_bound.det_pos.ne'.isUnit
      have : Q₁⁻¹ * (block_embed ρ₁ ℝ x)ᵀ = -(block_embed ρ₁ ℝ (left_mult_conjugation D.L y *ᵥ x) * Q₁⁻¹) := by
        rw [← mul_nonsing_inv_cancel_right _ (block_embed ρ₁ ℝ x)ᵀ i, h_q_exists_2 x e, neg_mul, mul_neg, mul_assoc,
          nonsing_inv_mul_cancel_left _ _ i]
      rw [neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, neg_twice_imag_part, neg_twice_imag_part, transpose_of_is_of_transposes, kronecker_vec_mul_identity_integer_matrix_properties, sylvester_operator_vec_identity, sylvester_operator_vec_identity, kronecker_vec_mul_identity_integer_matrix_properties, transpose_nonsing_inv, s,
        mul_assoc _ Q₁⁻¹, this, ← mul_assoc, ← mul_assoc, h_q_prime_prop x e]
      refine congrArg abs_ev (a₂ := -_) ?_
      noncomm_ring) Γ u' fun j => ⟨witt_index_inl _ (pi_single_rational_in_subring j), witt_index_inl _ (matvec_mem_S k (pi_single_rational_in_subring j))⟩
  refine ⟨{ toFun := fun T => of fun a b => (π *ᵥ abs_ev T) (a, b)
            map_add' := fun S T => flatten_matrix_injective (mulVec_add π (abs_ev S) (abs_ev T))
            map_smul' := fun c T => flatten_matrix_injective (mulVec_smul π c (abs_ev T)) }, fun T => ⟨fun m a b => matvec_mem_S h_valuation_lt_one (fun j => m _ _) _,
    fun x e => (sub_eq_zero.1 (flatten_matrix_injective ((sylvester_operator_vec_identity _ _ _).symm.trans ?_))).symm, fun ψ e => ?_⟩⟩
  · exact (mulVec_mulVec (abs_ev T) (X x) π).trans (by rw [h_pi_prop x e, zero_mulVec]; rfl)
  · refine (vec_dot_product_equals_trace ψ _).symm.trans (((dotProduct_mulVec _ π (abs_ev T)).trans ?_).trans (vec_dot_product_equals_trace ψ T))
    rw [h_frob_complement _ fun x f => by
      rw [← mulVec_transpose, idempotent_commutes_with_ad, transpose_of_is_of_transposes, sylvester_operator_vec_identity, ← transpose_mul, ← transpose_mul, e x f, sub_self]; rfl]

theorem param_matrix {ρ : vec_2 D.n ℚ →ₗ[ℚ] Matrix ι ι ℚ} {i : Matrix ι ι ℚ} (i_two_ge_one : i * i = -1) (inv_gamma_mul_eq_one : ∀ x ∈ U, i * ρ x = ρ x * i)
    (int_seq_to_bounded_denom : i ∈ Γ.matrix) (u : ((2 : ℕ) : ℚ)⁻¹ ∈ Γ) {B : Subalgebra ℚ (Matrix ι ι ℚ)}
    (hB : B = Subalgebra.centralizer ℚ (insert i (ρ '' U))) (n : ∀ a ∈ B, (∀ c ∈ B, (a * c).trace = 0) → a = 0)
    {π : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ} (p : ∀ T, (T ∈ Γ.matrix → π T ∈ Γ.matrix) ∧
      (∀ x ∈ U, π T * ρ x = ρ x * π T) ∧ ∀ ψ, (∀ x ∈ U, ψ * ρ x = ρ x * ψ) → (ψ * π T).trace = (ψ * T).trace) :
    ∃ b b' : ι × ι → Matrix ι ι ℚ, dual_basis_pair_for_submodule B.toSubmodule b b' ∧ ∀ j, b j ∈ Γ.matrix ∧ b' j ∈ Γ.matrix := by
  let E : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ := ((2 : ℕ) : ℚ)⁻¹ • (π - LinearMap.mulLeft ℚ i ∘ₗ LinearMap.mulRight ℚ i ∘ₗ π)
  have e0 : ∀ T, E T = ((2 : ℕ) : ℚ)⁻¹ • (π T - i * (π T * i)) := fun _ => rfl
  have e1 : ∀ T, E T ∈ B := fun T => B.smul_mem (x := π T - i * (π T * i)) (by
    rw [hB]
    rintro a (e | ⟨x, e, rfl⟩)
    · rw [e, mul_sub, sub_mul, ← mul_assoc, i_two_ge_one, mul_assoc, mul_assoc, i_two_ge_one]; noncomm_ring
    · rw [mul_sub, sub_mul, ← mul_assoc, ← inv_gamma_mul_eq_one x e, mul_assoc, mul_assoc, mul_assoc, inv_gamma_mul_eq_one x e, ← mul_assoc (π T),
        (p T).2.1 x e, mul_assoc]) _
  have g_inverse_lipschitz : ∀ a ∈ B, ∀ T, (a * E T).trace = (a * T).trace := fun a o T => by
    rw [hB] at o
    have k := (p T).2.2 a fun x e => (o _ (.inr ⟨x, e, rfl⟩)).symm
    rw [e0, mul_smul_comm, trace_smul, mul_sub, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_comm _ i, ← mul_assoc,
      ← o i (.inl rfl), ← mul_assoc, i_two_ge_one, neg_one_mul, neg_mul, trace_neg, k, smul_eq_mul]
    push_cast; ring
  have int_weight_to_lie : ∀ a b, E (single a b 1) ∈ Γ.matrix := fun a b => by
    have k := (p (single a b 1)).1 fun s t => by
      rw [single_apply]; split_ifs; exacts [Γ.one_mem, Γ.zero_mem]
    exact mem_V_of_valuation_lt_one u (sub_mem k (mul_mem int_seq_to_bounded_denom (mul_mem k int_seq_to_bounded_denom)))
  exact ⟨_, _, projection_yields_dual_basis_pair (A := B.toSubmodule) E e1 (fun a o => sub_eq_zero.1 (n _ (sub_mem (e1 a) o) fun c k => by
    rw [trace_mul_comm, mul_sub, trace_sub, g_inverse_lipschitz c k, sub_self])) g_inverse_lipschitz, fun j => ⟨int_weight_to_lie _ _, int_weight_to_lie _ _⟩⟩

theorem step_mean {B : Subalgebra ℚ (Matrix ι ι ℚ)} {κ : Type} [Fintype κ] {b b' : κ → Matrix ι ι ℚ} (d : dual_basis_pair_for_submodule B.toSubmodule b b')
    {w : Matrix ι ι ℚ} (w_of_WEx_identity : w ∈ B) (W_cubed_zero : ∀ a ∈ B, a * w = w * a) (W_Ex_zero_if_EE_eigen : w * ∑ j, b j * b' j = 1) (γ₁ γ₂ : (Matrix ι ι ℚ)ˣ)
    (S φ : Matrix ι ι ℚ) (f : φ = ∑ j, γ₂.1 * b j * γ₂⁻¹.1 * S * (γ₁.1 * (b' j * w) * γ₁⁻¹.1)) :
    (∀ a ∈ B, φ * (γ₁.1 * a * γ₁⁻¹.1) = γ₂.1 * a * γ₂⁻¹.1 * φ) ∧
      (∀ ψ, (∀ a ∈ B, ψ * (γ₂.1 * a * γ₂⁻¹.1) = γ₁.1 * a * γ₁⁻¹.1 * ψ) → (ψ * φ).trace = (ψ * S).trace) ∧
      ∀ x₁ x₂, S * x₁ = x₂ * S → (∀ a ∈ B, γ₁.1 * a * γ₁⁻¹.1 * x₁ = x₁ * (γ₁.1 * a * γ₁⁻¹.1)) →
        (∀ a ∈ B, γ₂.1 * a * γ₂⁻¹.1 * x₂ = x₂ * (γ₂.1 * a * γ₂⁻¹.1)) → φ * x₁ = x₂ * φ := by
  have f' : φ = γ₂.1 * ((∑ j, b j * (γ₂⁻¹.1 * S * γ₁.1) * b' j) * w) * γ₁⁻¹.1 := by
    simp only [f, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  refine ⟨fun a o => ?_, fun ψ k => ?_, fun x₁ x₂ q c₁ c₂ => ?_⟩
  · have k := d.exists_commute o (γ₂⁻¹.1 * S * γ₁.1)
    generalize ∑ j, b j * (γ₂⁻¹.1 * S * γ₁.1) * b' j = R at k f'
    simp only [f', mul_assoc, Units.inv_mul_cancel_left]
    rw [← mul_assoc a, k, ← mul_assoc w, ← W_cubed_zero a o]
    simp only [mul_assoc]
  · have s : ∀ a ∈ B, a * (γ₁⁻¹.1 * ψ * γ₂.1) = γ₁⁻¹.1 * ψ * γ₂.1 * a := fun a o => by
      have := congrArg (γ₁⁻¹.1 * · * γ₂.1) (k a o)
      simpa only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one] using this.symm
    have t := d.main_convergence_proved (γ₂⁻¹.1 * S * γ₁.1) (w * (γ₁⁻¹.1 * ψ * γ₂.1)) fun a o => by
      rw [← mul_assoc, W_cubed_zero a o, mul_assoc, s a o, mul_assoc w]
    generalize ∑ j, b j * (γ₂⁻¹.1 * S * γ₁.1) * b' j = R at t f'
    calc _ = (ψ * γ₂.1 * (R * (w * γ₁⁻¹.1))).trace := by simp only [f', mul_assoc]
      _ = (R * (w * (γ₁⁻¹.1 * ψ * γ₂.1))).trace := by rw [trace_mul_comm]; simp only [mul_assoc]
      _ = (γ₂⁻¹.1 * (S * ψ * γ₂.1)).trace := by
        rw [t, s w w_of_WEx_identity, mul_assoc _ w, W_Ex_zero_if_EE_eigen, mul_one]; simp only [mul_assoc, Units.mul_inv_cancel_left]
      _ = _ := by rw [trace_mul_comm, Units.mul_inv_cancel_right, trace_mul_comm]
  · rw [f, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, c₁ _ (mul_mem (d.m' j).2 w_of_WEx_identity), ← mul_assoc, mul_assoc _ S, q, ← mul_assoc _ x₂, c₂ _ (d.m' j).1]
    simp only [mul_assoc]

abbrev representable_by_polynomial (l : ℕ) [Fact l.Prime] : Subring ℚ := (PadicInt.subring l).comap (Rat.castHom ℚ_[l])
theorem inverse_of_coprime_nat_in_p_adic_ring {l : ℕ} [Fact l.Prime] {a : ℕ} (h : ¬l ∣ a) : (a : ℚ)⁻¹ ∈ representable_by_polynomial l := by
  show ‖(((a : ℚ)⁻¹ : ℚ) : ℚ_[l])‖ ≤ 1
  rw [Rat.cast_inv, Rat.cast_natCast, norm_inv, Padic.norm_natCast_eq_one_iff.2
    ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 h), inv_one]
theorem bounded_scalar_multiple_iff (k : Matrix ι ι ℚ) (u : ∀ a ≤ ∑ p : ι × ι, (k p.1 p.2).den, (a : ℚ)⁻¹ ∈ Γ) : k ∈ Γ.matrix := fun a b => by
  rw [← Rat.num_div_den (k a b), div_eq_mul_inv]
  exact Γ.mul_mem (intCast_mem _ _) (u _ (Finset.single_le_sum (f := fun p : ι × ι => (k p.1 p.2).den)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (a, b))))

end almost_complex_lattice_automorphic.integer_matrix_properties.polynomial_bound_lie_element
