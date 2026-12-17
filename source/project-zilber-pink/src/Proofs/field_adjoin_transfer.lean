import Proofs.valuation_height_bounds_3
import Proofs.integral_closure_valuation_subring
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym full_point approximation_structure_probabilistic_independence_bounds good_set_conditions bounded_coefficient_condition_bounded_growth_radical fiber_action_on_point extend_action)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 presentation_data_descent_data_frobenius_lifting good_element_structure_valuation_integral_closure_convergence truncation_cone_approximation lattice_reindexing_linear_maps integer_matrix_properties)

section
variable {g M m n : ℕ} {L : Type} [Field L] [CharZero L]

theorem mem_of_int_mul {σ : Type} {T : σ → L} {N : ℕ} (hN : 0 < N) {a : L} (h : (N : L) * a ∈ over_element_in_subring T) : a ∈ integral_closure_with_rationals T := by
  have triangular_action_conditions : (N : L) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have : a = (((N : ℚ)⁻¹ : ℚ) : L) * (N * a) := by push_cast; field_simp
  rw [this]
  exact mul_mem (linear_recurrence_and_polynomial_bounds.mem_adjoin_of_ratCast T _) (linear_recurrence_and_polynomial_bounds.subset_transcendence_valuation_bounds h)

theorem fin_succ_equiv_apply (w : Fin (n + 1) → ℂ) (i : Fin (n + 1)) : matrix_to_complex w (finSuccEquiv n i) = w i := by simp [matrix_to_complex]

theorem auxiliary_structure_for_height_bound.mono {I : index_data_structure g M m} {c₀ : separating_model_data g M} {T : Fin (n + 1) → L} {ξ : Fin m → L} {Y Y' : ℕ}
    {J : MvPolynomial (Fin (n + 1)) ℤ} {S : Set (spectral_decomposition_core g n m)} {Γ : Subgroup (multiplicative_submultiplicative (g + g))} {ρ : Bool → Γ →* multiplicative_submultiplicative g}
    (h : auxiliary_structure_for_height_bound I c₀ T ξ Y J S Γ ρ) (hY : Y ≤ Y') : auxiliary_structure_for_height_bound I c₀ T ξ Y' J S Γ ρ := by
  have hR : (Y : ℝ) ≤ Y' := by exact_mod_cast hY
  exact { h with
    size := ⟨h.size.1.trans hR, h.size.2.trans (Real.exp_le_exp.2 hR)⟩
    deg := h.deg.trans hY
    bounded_cover := fun w => let ⟨A, a, b⟩ := h.bounded_cover w; ⟨A, a.trans hR, b⟩ }

def mem_open_map_mul (l : ℕ) (c₀ : separating_model_data g M) (q : approximation_structure_probabilistic_independence_bounds (g + g) (Fin m)) : (Fin m → ℂ) × (lie_algebra_basis_structure g → ℂ) × (lie_algebra_basis_structure g → ℂ) :=
  (q.2, pair_well_formed l c₀ (sum_deriv_f_eval q), pair_well_formed l c₀ (auxiliary_main q))

variable (G : field_data g L) (T : Fin (n + 1) → L) (ξ : Fin m → L)
def field_data.x (i : Fin m) : G.K T ξ := ⟨ξ i, IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))⟩
def field_data.a (a : lie_algebra_basis_structure g) : G.K T ξ := ⟨G.U a, IntermediateField.subset_adjoin _ _ (Or.inl (Or.inr ⟨a, rfl⟩))⟩
def field_data.b (a : lie_algebra_basis_structure g) : G.K T ξ := ⟨G.U' a, IntermediateField.subset_adjoin _ _ (Or.inr ⟨a, rfl⟩)⟩

theorem field_iso_eq_iff_index_eq {c₀ : separating_model_data g M} {l : ℕ} {σ σ' : L ≃ₐ[kernel_sub T] L} {p p' : spectral_decomposition_core g n m}
    (h : compatible_embedding_predicate G c₀ l T ξ (fun a => G.j (σ a)) p) (h' : compatible_embedding_predicate G c₀ l T ξ (fun a => G.j (σ' a)) p') :
    lift_zmod_equidistribution_approximation (G.K T ξ) σ = lift_zmod_equidistribution_approximation (G.K T ξ) σ' ↔ mem_open_map_mul l c₀ p.2 = mem_open_map_mul l c₀ p'.2 := by
  constructor
  · intro e
    have e' : ∀ x : G.K T ξ, G.j (σ x) = G.j (σ' x) := fun x => congrArg G.j (DFunLike.congr_fun e x)
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun a => ?_) (funext fun a => ?_))
    · exact (h.2.1 i).trans ((e' (G.x T ξ i)).trans (h'.2.1 i).symm)
    · exact (h.2.2.2 a).1.symm.trans ((e' (G.a T ξ a)).trans (h'.2.2.2 a).1)
    · exact (h.2.2.2 a).2.symm.trans ((e' (G.b T ξ a)).trans (h'.2.2.2 a).2)
  · intro e
    refine IntermediateField.adjoin_algHom_ext (kernel_sub T) fun x hx => G.j.injective ?_
    change G.j (σ x) = G.j (σ' x)
    rcases hx with ((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩
    · exact (h.2.1 i).symm.trans ((congrFun (congrArg (·.1) e) i).trans (h'.2.1 i))
    · exact (h.2.2.1 k).trans (h'.2.2.1 k).symm
    · exact (h.2.2.2 a).1.trans ((congrFun (congrArg (·.2.1) e) a).trans (h'.2.2.2 a).1.symm)
    · exact (h.2.2.2 a).2.trans ((congrFun (congrArg (·.2.2) e) a).trans (h'.2.2.2 a).2.symm)
end

theorem gamma_action_preserves_relation (hA : galois_height_theory) {g M : ℕ} (lv : OpSubgroupStructure g M) {c₀ : separating_model_data g M} {γ : multiplicative_submultiplicative g} (hγ : γ ∈ lift_matrix_invariance g M ∧ approx_mod_integer 4 γ.1 1) {l : ℕ}
    (hl : 0 < l) {τ τ' : triplet_structure g} (h : τ ∈ symm_implies g) (h0 : rational_theta_series M τ c₀ ≠ 0) (h' : τ' ∈ symm_implies g) (k_nonneg : rational_theta_series M τ' c₀ ≠ 0)
    (e : pair_well_formed l c₀ τ = pair_well_formed l c₀ τ') : pair_well_formed l c₀ (multiplicative_action_instance γ.1 τ) = pair_well_formed l c₀ (multiplicative_action_instance γ.1 τ') := by
  obtain ⟨-, k, hk⟩ := hA g M lv c₀ γ hγ.1 hγ.2
  funext b
  have hb : γ.1 *ᵥ ((γ⁻¹).1 *ᵥ b) = b := by
    rw [mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, one_mulVec]
  have a1 := ((hk τ h h0).2.2 l hl).1 ((γ⁻¹).1 *ᵥ b)
  have a2 := ((hk τ' h' k_nonneg).2.2 l hl).1 ((γ⁻¹).1 *ᵥ b)
  rw [hb] at a1 a2
  rw [e, a2] at a1
  exact (mul_left_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _)) a1).symm

theorem exists_normal_finite_index_subgroup {g : ℕ} {Γ : Type} [Group Γ] (ρ : Bool → Γ →* multiplicative_submultiplicative g) (N : ℕ) (hN : 0 < N) :
    ∃ H : Subgroup Γ, H.Normal ∧ H.FiniteIndex ∧ ∀ h ∈ H, ∀ j, approx_mod_integer N (ρ j h).1 1 := by
  haveI : NeZero N := ⟨hN.ne'⟩
  let f : Bool → Γ →* matrix_over g (ZMod N) := fun j =>
    (RingHom.mapMatrix (Int.castRingHom (ZMod N))).toMonoidHom.comp ((symplecticGroup (Fin g) ℤ).subtype.comp (ρ j))
  let ψ := (Pi.monoidHom f).toHomUnits
  refine ⟨ψ.ker, inferInstance, inferInstance, fun h hh j a b => ?_⟩
  have e : f j h = 1 := congrFun (congrArg Units.val (MonoidHom.mem_ker.1 hh)) j
  have e2 : (((ρ j h).1 a b : ℤ) : ZMod N) = (1 : matrix_over g (ZMod N)) a b := congrFun (congrFun e a) b
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Matrix.sub_apply, Int.cast_sub, e2, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem constant_function_satisfies_analytic_and_growth {d : Type} (r : ℝ) (y : d → ℂ) : analytic_function_algebraic_dependence r y (fun _ => 1) ∧ exponential_growth_rate (fun _ => 1) 0 := by
  refine ⟨⟨analyticOnNhd_const, Polynomial.X - Polynomial.C 1, Polynomial.monic_X_sub_C _, fun u _ => by simp⟩,
    1, one_ne_zero, ?_⟩
  simp only [ex, Rat.cast_zero, zero_mul, mul_zero, Complex.exp_zero, div_one]
  exact tendsto_const_nhds

theorem exp_bound_polynomial {X K e c sc_reaches_class : ℕ} (hX : 2 ≤ X) (h : (sc_reaches_class : ℝ) ≤ Real.exp ((((X ^ (e + 1) : ℕ) : ℝ) + K) ^ c)) :
    sc_reaches_class ≤ 2 ^ (X + K) ^ ((e + 1) * c + 1) := by
  have a : X ^ (e + 1) + K ≤ (X + K) ^ (e + 1) :=
    le_trans (Nat.add_le_add_left (Nat.le_self_pow (by omega) K) _) (pow_add_pow_le (by omega) (by omega) (by omega))
  have b : 2 * (X ^ (e + 1) + K) ^ c ≤ (X + K) ^ ((e + 1) * c + 1) := by
    rw [pow_succ' (X + K), pow_mul]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left a _)
  refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num) b)
  have d : Real.exp (((X ^ (e + 1) + K) ^ c : ℕ) : ℝ) ≤ 4 ^ (X ^ (e + 1) + K) ^ c := by
    rw [← mul_one ((_ : ℕ) : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  have : (sc_reaches_class : ℝ) ≤ 2 ^ (2 * (X ^ (e + 1) + K) ^ c) := by
    rw [pow_mul]
    refine h.trans (le_trans (le_of_eq ?_) (d.trans (le_of_eq (by norm_num))))
    push_cast; rfl
  exact_mod_cast this
end matrix_quadratic_form_bounds.number_theoretic_transfer
