module
public import Proofs.modular_data_recursive_lift

@[expose] public section

open scoped BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

namespace modular_data_structure
variable (L : modular_data_structure)

abbrev zmod_q0_pow_b0 : Type := ZMod ((L.q₀ : ℕ) ^ L.b₀)
abbrev zmod_q0_pow_b1 : Type := ZMod ((L.q₀ : ℕ) ^ L.b₁)
abbrev assignment_family : Type := (k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))
abbrev pair_zmod_function_space : Type := Fin L.N → L.zmod_q0_pow_b1 × L.zmod_q0_pow_b0

def transfer_data_e7_padic_matrix_and_dense_action : saturation_set → L.assignment_family := fun ω k => L.X k ω

def partition_data : saturation_set → L.pair_zmod_function_space := fun ω j => (L.right_divisibility j ω, L.polynomial_closure j ω)

theorem additive_map_preserves_independence {Γ Δ : Type} [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] {E : saturation_set → Γ}
    (h : proper_analytic_action_data E) (f : Γ →+ Δ) (hf : Function.Surjective f) : proper_analytic_action_data fun ω => f (E ω) :=
  proper_analytic_action_data.comp h (surjective_add_hom_is_measurable f hf)

def snd_drop_first : L.assignment_family × L.zmod_q0_pow_b0 × L.zmod_q0_pow_b1 × L.pair_zmod_function_space →+ L.zmod_q0_pow_b0 × L.zmod_q0_pow_b1 × L.pair_zmod_function_space := AddMonoidHom.snd _ _

def toC : L.assignment_family × L.zmod_q0_pow_b0 × L.zmod_q0_pow_b1 × L.pair_zmod_function_space →+ L.pair_zmod_function_space :=
  (AddMonoidHom.snd L.zmod_q0_pow_b1 L.pair_zmod_function_space).comp ((AddMonoidHom.snd L.zmod_q0_pow_b0 (L.zmod_q0_pow_b1 × L.pair_zmod_function_space)).comp L.snd_drop_first)

def toX : L.assignment_family × L.zmod_q0_pow_b0 × L.zmod_q0_pow_b1 × L.pair_zmod_function_space →+ L.assignment_family := AddMonoidHom.fst _ _

theorem of_modular_lift_approximations : proper_analytic_action_data (pair_height_add L.transfer_data_e7_padic_matrix_and_dense_action L.partition_data) :=
  additive_map_preserves_independence L.equiv_extension_preserves_injectivity (L.toX.prod L.toC) (by rintro ⟨x, c⟩; exact ⟨(x, 0, 0, c), rfl⟩)

theorem of_Z : proper_analytic_action_data (pair_height_add L.transfer_data_e7_padic_matrix_and_dense_action L.Z) :=
  additive_map_preserves_independence L.equiv_extension_preserves_injectivity (L.toX.prod ((AddMonoidHom.fst L.zmod_q0_pow_b0 (L.zmod_q0_pow_b1 × L.pair_zmod_function_space)).comp L.snd_drop_first))
    (by rintro ⟨x, z⟩; exact ⟨(x, z, 0, 0), rfl⟩)

theorem of_indexed_pair {j : ℕ} (hj : j < L.N) : proper_analytic_action_data (pair_height_add (pair_height_add L.transfer_data_e7_padic_matrix_and_dense_action (L.polynomial_closure j)) (L.right_divisibility j)) := by
  let toJ : L.assignment_family × L.zmod_q0_pow_b0 × L.zmod_q0_pow_b1 × L.pair_zmod_function_space →+ L.zmod_q0_pow_b1 × L.zmod_q0_pow_b0 :=
    (Pi.evalAddMonoidHom (fun _ : Fin L.N => L.zmod_q0_pow_b1 × L.zmod_q0_pow_b0) ⟨j, hj⟩).comp L.toC
  exact additive_map_preserves_independence L.equiv_extension_preserves_injectivity ((L.toX.prod ((AddMonoidHom.snd L.zmod_q0_pow_b1 L.zmod_q0_pow_b0).comp toJ)).prod
    ((AddMonoidHom.fst L.zmod_q0_pow_b1 L.zmod_q0_pow_b0).comp toJ))
    (by rintro ⟨⟨x, z⟩, r⟩; exact ⟨(x, 0, 0, Pi.single ⟨j, hj⟩ (r, z)), by simp [toJ, toC, snd_drop_first, toX]⟩)

abbrev closure_transfer_across_spans : ℕ := (L.q₀ : ℕ) ^ (2 * L.b - 1)
abbrev q0_pow_2b_minus_1_times_n : ℕ := (L.q₀ : ℕ) ^ ((2 * L.b - 1) * L.n)
abbrev diag_neg_one_conjugation : ℕ := (L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - L.n)

def ρ : ℤ := ∑ k ∈ Finset.range L.n, (L.closure_transfer_across_spans : ℤ) ^ k

theorem principal_span_pow : (L.closure_transfer_across_spans : ℤ) ^ L.n = (L.q0_pow_2b_minus_1_times_n : ℤ) := by
  simp only [closure_transfer_across_spans, q0_pow_2b_minus_1_times_n]
  push_cast
  rw [← pow_mul]

theorem q0_pow_2bn_eq_mul_B0 : L.diag_neg_one_conjugation = L.q0_pow_2b_minus_1_times_n * L.B₀ := by
  simp only [diag_neg_one_conjugation, q0_pow_2b_minus_1_times_n, B₀]
  rw [← pow_add]
  congr 1
  have h1 := L.b_at_least_one
  have h2 : L.n ≤ 2 * L.b * L.n := Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.sub_mul, one_mul]
  omega

theorem q0_pow_2bn_eq_mul_B0_int : (L.diag_neg_one_conjugation : ℤ) = (L.q0_pow_2b_minus_1_times_n : ℤ) * (L.B₀ : ℤ) := by
  rw [L.q0_pow_2bn_eq_mul_B0]
  push_cast
  ring

theorem q0_pow_b1_divisibility : L.q0_pow_2b_minus_1_times_n ∣ (L.q₀ : ℕ) ^ L.b₁ := by
  apply pow_dvd_pow
  have := L.b_bound
  calc (2 * L.b - 1) * L.n ≤ 2 * L.b * L.n := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ ≤ L.b₁ := this

def crt_map_modular_lift_approximations (p : ZMod L.q0_pow_2b_minus_1_times_n × ZMod ((L.q₀ : ℕ) ^ L.b₀)) : ZMod L.diag_neg_one_conjugation :=
  ((p.1.val + L.q0_pow_2b_minus_1_times_n * p.2.val : ℕ) : ZMod L.diag_neg_one_conjugation)

theorem crt_map_well_defined (p : ZMod L.q0_pow_2b_minus_1_times_n × ZMod ((L.q₀ : ℕ) ^ L.b₀)) : p.1.val + L.q0_pow_2b_minus_1_times_n * p.2.val < L.diag_neg_one_conjugation := by
  rw [L.q0_pow_2bn_eq_mul_B0]
  have h1 := ZMod.val_lt p.1
  have h2 := ZMod.val_lt p.2
  calc p.1.val + L.q0_pow_2b_minus_1_times_n * p.2.val < L.q0_pow_2b_minus_1_times_n + L.q0_pow_2b_minus_1_times_n * p.2.val := by omega
    _ = L.q0_pow_2b_minus_1_times_n * (p.2.val + 1) := by ring
    _ ≤ L.q0_pow_2b_minus_1_times_n * L.B₀ := Nat.mul_le_mul_left _ h2

theorem encoding_function_with_constraints_is_injective : Function.Injective L.crt_map_modular_lift_approximations := by
  intro p p' h
  have boolean_component_weight := congrArg ZMod.val h
  simp only [crt_map_modular_lift_approximations] at boolean_component_weight
  rw [ZMod.val_natCast_of_lt (L.crt_map_well_defined p), ZMod.val_natCast_of_lt (L.crt_map_well_defined p')] at boolean_component_weight
  have hpos : 0 < L.q0_pow_2b_minus_1_times_n := Nat.pos_of_ne_zero (NeZero.ne _)
  have h1 : p.1.val = p'.1.val := by
    have := congrArg (· % L.q0_pow_2b_minus_1_times_n) boolean_component_weight
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] using this
  have h2 : p.2.val = p'.2.val := by
    have := congrArg (· / L.q0_pow_2b_minus_1_times_n) boolean_component_weight
    simpa [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (ZMod.val_lt _)] using this
  exact Prod.ext (ZMod.val_injective _ h1) (ZMod.val_injective _ h2)

def crt_equiv_modular_lift_approximations : ZMod L.q0_pow_2b_minus_1_times_n × ZMod ((L.q₀ : ℕ) ^ L.b₀) ≃ ZMod L.diag_neg_one_conjugation :=
  Equiv.ofBijective L.crt_map_modular_lift_approximations ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨L.encoding_function_with_constraints_is_injective, by simp [ZMod.card, L.q0_pow_2bn_eq_mul_B0, B₀]⟩)

def mul_rho_add_hom : L.zmod_q0_pow_b1 →+ ZMod L.q0_pow_2b_minus_1_times_n :=
  (AddMonoidHom.mulLeft (L.ρ : ZMod L.q0_pow_2b_minus_1_times_n)).comp (ZMod.castHom L.q0_pow_b1_divisibility (ZMod L.q0_pow_2b_minus_1_times_n)).toAddMonoidHom

theorem mul_rho_add_hom_apply (r : L.zmod_q0_pow_b1) : L.mul_rho_add_hom r = ((L.ρ * (r.val : ℤ) : ℤ) : ZMod L.q0_pow_2b_minus_1_times_n) := by
  show (L.ρ : ZMod L.q0_pow_2b_minus_1_times_n) * (ZMod.castHom L.q0_pow_b1_divisibility (ZMod L.q0_pow_2b_minus_1_times_n)) r = _
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  simp only [Int.cast_mul, Int.cast_natCast]

theorem rho_is_unit : IsUnit (L.ρ : ZMod L.q0_pow_2b_minus_1_times_n) := by
  rcases Nat.eq_zero_or_pos L.n with h | h
  · have h1 : L.q0_pow_2b_minus_1_times_n = 1 := by simp [q0_pow_2b_minus_1_times_n, h]
    haveI : Subsingleton (ZMod     L.q0_pow_2b_minus_1_times_n) := by rw [h1]; infer_instance
    exact isUnit_of_subsingleton   _
  · obtain ⟨m, hm⟩ : ∃ m, L.n = m + 1 := ⟨L.n - 1, by omega⟩
    have hρ : (L.ρ : ZMod L.q0_pow_2b_minus_1_times_n) =
        1 + (L.closure_transfer_across_spans : ZMod L.q0_pow_2b_minus_1_times_n) * ∑ k ∈ Finset.range m, (L.closure_transfer_across_spans : ZMod L.q0_pow_2b_minus_1_times_n) ^ k := by
      simp only [ρ]
      rw [show Finset.range L.n = Finset.range (m + 1) by rw [hm], Finset.sum_range_succ']
      push_cast
      rw [Finset.mul_sum]
      simp only [pow_succ, pow_zero]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hρ]
    apply IsNilpotent.isUnit_one_add
    refine ⟨L.n, ?_⟩
    have hz : (L.closure_transfer_across_spans : ZMod L.q0_pow_2b_minus_1_times_n) ^ L.n = 0 := by
      have h2 : (L.closure_transfer_across_spans : ℕ) ^ L.n = L.q0_pow_2b_minus_1_times_n := by simp only [closure_transfer_across_spans, q0_pow_2b_minus_1_times_n, ← pow_mul]
      rw [← Nat.cast_pow, h2, ZMod.natCast_self]
    rw [mul_pow, hz, zero_mul]

theorem mul_rho_add_hom_surjective : Function.Surjective L.mul_rho_add_hom := by
  intro y
  obtain ⟨u, hu⟩ := L.rho_is_unit
  obtain ⟨r, hr⟩ := ZMod.ringHom_surjective (ZMod.castHom L.q0_pow_b1_divisibility (ZMod L.q0_pow_2b_minus_1_times_n)) (↑u⁻¹ * y)
  refine ⟨r, ?_⟩
  have : L.mul_rho_add_hom r = (L.ρ : ZMod L.q0_pow_2b_minus_1_times_n) * ZMod.castHom L.q0_pow_b1_divisibility (ZMod L.q0_pow_2b_minus_1_times_n) r := rfl
  rw [this, hr, ← hu]
  simp

def lift_quotient (r : L.zmod_q0_pow_b1) : L.zmod_q0_pow_b0 := ((L.ρ * (r.val : ℤ) / (L.q0_pow_2b_minus_1_times_n : ℤ) : ℤ) : L.zmod_q0_pow_b0)

def shift_equiv_modular_lift_approximations : L.zmod_q0_pow_b1 × L.zmod_q0_pow_b0 ≃ L.zmod_q0_pow_b1 × L.zmod_q0_pow_b0 where
  toFun p := (p.1, p.2 + L.lift_quotient p.1)
  invFun p := (p.1, p.2 - L.lift_quotient p.1)
  left_inv p := by simp
  right_inv p := by simp

theorem crt_map_formula (r : L.zmod_q0_pow_b1) (z : L.zmod_q0_pow_b0) : L.crt_map_modular_lift_approximations (L.mul_rho_add_hom r, z + L.lift_quotient r) =
    ((L.ρ * (r.val : ℤ) + (L.closure_transfer_across_spans : ℤ) ^ L.n * (z.val : ℤ) : ℤ) : ZMod L.diag_neg_one_conjugation) := by
  set x := L.ρ * (r.val : ℤ) with hx
  have ha : ((L.mul_rho_add_hom r).val : ℤ) = x % L.q0_pow_2b_minus_1_times_n := by rw [mul_rho_add_hom_apply, ZMod.val_intCast]
  have hc : ((L.lift_quotient r).val : ℤ) = x / L.q0_pow_2b_minus_1_times_n % L.B₀ := by
    rw [lift_quotient, ZMod.val_intCast]
  have hz : (((z + L.lift_quotient r).val : ℕ) : ℤ) = ((z.val : ℤ) + x / L.q0_pow_2b_minus_1_times_n) % L.B₀ := by
    rw [ZMod.val_add, Int.natCast_mod, Nat.cast_add, hc]
    show ((z.val : ℤ) + x / L.q0_pow_2b_minus_1_times_n % L.B₀) % (L.B₀ : ℤ) = _
    rw [Int.add_emod_emod]
  have hr : L.crt_map_modular_lift_approximations (L.mul_rho_add_hom r, z + L.lift_quotient r) =
      ((((L.mul_rho_add_hom r).val : ℤ) + (L.q0_pow_2b_minus_1_times_n : ℤ) * (((z + L.lift_quotient r).val : ℕ) : ℤ) : ℤ) : ZMod L.diag_neg_one_conjugation) := by
    simp [crt_map_modular_lift_approximations]
  rw [hr, ha, hz, L.principal_span_pow, ZMod.intCast_eq_intCast_iff_dvd_sub]
  refine ⟨((z.val : ℤ) + x / L.q0_pow_2b_minus_1_times_n) / L.B₀, ?_⟩
  rw [L.q0_pow_2bn_eq_mul_B0_int]
  have e1 := Int.emod_add_mul_ediv x (L.q0_pow_2b_minus_1_times_n : ℤ)
  have e2 := Int.emod_add_mul_ediv ((z.val : ℤ) + x / L.q0_pow_2b_minus_1_times_n) (L.B₀ : ℤ)
  linear_combination (-1 : ℤ) * e1 - (L.q0_pow_2b_minus_1_times_n : ℤ) * e2

def linear_combination_map_modular_lift_approximations : saturation_set → (Fin L.N → ZMod L.diag_neg_one_conjugation) :=
  fun ω j => ((L.ρ * inv_apply_2 (L.right_divisibility j) ω + (L.closure_transfer_across_spans : ℤ) ^ L.n * inv_apply_2 (L.polynomial_closure j) ω : ℤ) : ZMod L.diag_neg_one_conjugation)

theorem linear_combination_satisfies_property : measurable_wrt L.linear_combination_map_modular_lift_approximations L.partition_data := by
  intro ω ω' h
  funext j
  have := congrFun h j
  simp only [partition_data, Prod.mk.injEq] at this
  simp only [linear_combination_map_modular_lift_approximations, inv_apply_2, this.1, this.2]

theorem linear_combination_is_good (hC : proper_analytic_action_data L.partition_data) : proper_analytic_action_data L.linear_combination_map_modular_lift_approximations := by
  let fiber_chain_relation_proof := Equiv.piCongrRight fun _ : Fin L.N => L.shift_equiv_modular_lift_approximations
  let h2 : L.pair_zmod_function_space →+ (Fin L.N → ZMod L.q0_pow_2b_minus_1_times_n × L.zmod_q0_pow_b0) :=
    Pi.addMonoidHom fun j => (L.mul_rho_add_hom.prodMap (AddMonoidHom.id L.zmod_q0_pow_b0)).comp
      (Pi.evalAddMonoidHom (fun _ : Fin L.N => L.zmod_q0_pow_b1 × L.zmod_q0_pow_b0) j)
  have pfaffian_as_determinant_of_submatrix : Function.Surjective h2 := by
    intro d
    refine ⟨fun j => ((L.mul_rho_add_hom_surjective (d j).1).choose, (d j).2), ?_⟩
    funext j
    show (L.mul_rho_add_hom (L.mul_rho_add_hom_surjective (d j).1).choose, (d j).2) = d j
    rw [(L.mul_rho_add_hom_surjective (d j).1).choose_spec]
  let crt_modular_lift_equiv := Equiv.piCongrRight fun _ : Fin L.N => L.crt_equiv_modular_lift_approximations
  have h1 := independent_family_measure.equiv_preserves_valid_config hC fiber_chain_relation_proof
  have h3 := independent_family_measure.equiv_preserves_valid_config (proper_analytic_action_data.comp h1 (surjective_add_hom_is_measurable h2 pfaffian_as_determinant_of_submatrix)) crt_modular_lift_equiv
  convert h3 using 1
  funext ω j
  change _ = L.crt_map_modular_lift_approximations (L.mul_rho_add_hom (L.right_divisibility j ω), L.polynomial_closure j ω + L.lift_quotient (L.right_divisibility j ω))
  rw [L.crt_map_formula]
  rfl

def height_pi_product (x : L.assignment_family) : ℤ := (∑ k : Fin L.n, (L.s : ℤ) ^ (k : ℕ) * ((x k).val : ℤ)) / (L.q₀ : ℤ) ^ L.n

def local_index_type (j : ℕ) : saturation_set → ZMod L.diag_neg_one_conjugation :=
  fun ω => ((L.height_pi_product (L.transfer_data_e7_padic_matrix_and_dense_action ω) + L.ρ * inv_apply_2 (L.right_divisibility j) ω + (L.closure_transfer_across_spans : ℤ) ^ L.n * inv_apply_2 (L.polynomial_closure j) ω : ℤ) : ZMod L.diag_neg_one_conjugation)

theorem shifted_combination_is_good : proper_analytic_action_data (fun ω (j : Fin L.N) => L.local_index_type j ω) := by
  obtain ⟨-, hC, hi⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp L.of_modular_lift_approximations
  have hT := L.linear_combination_is_good hC
  have h_mem_subring : Indep L.linear_combination_map_modular_lift_approximations L.transfer_data_e7_padic_matrix_and_dense_action := hi.symm.mono L.linear_combination_satisfies_property fun _ _ h => h
  have := (Indep.apply_equiv_x hT h_mem_subring fun x => Equiv.addLeft fun _ : Fin L.N => ((L.height_pi_product x : ℤ) : ZMod L.diag_neg_one_conjugation)).1
  convert this using 1
  funext ω j
  simp only [local_index_type, linear_combination_map_modular_lift_approximations, Equiv.coe_addLeft, Pi.add_apply]
  push_cast
  ring

end modular_data_structure
end additive_combinatorics_sieve
