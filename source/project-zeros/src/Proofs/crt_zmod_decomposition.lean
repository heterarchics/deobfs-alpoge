module
public import Proofs.crt_bilinear_bound

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space

def zmod_modular_reduction {rho_image_in_ball_2 : ℕ} (bounding_function_computation_height_and_lattice_definitions : ℕ) (L : product_finite_type → ZMod rho_image_in_ball_2) : product_finite_type → ZMod bounding_function_computation_height_and_lattice_definitions := fun ω => ((L ω).val : ZMod bounding_function_computation_height_and_lattice_definitions)

def zmod_quotient_mod {rho_image_in_ball_2 : ℕ} (bounding_function_computation_height_and_lattice_definitions v : ℕ) [NeZero v] (L : product_finite_type → ZMod rho_image_in_ball_2) : product_finite_type → Fin v :=
  fun ω => ⟨((L ω).val / bounding_function_computation_height_and_lattice_definitions) % v, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne v))⟩

theorem eq_of_mod_div_eq {rho_image_in_ball_2 : ℕ} [NeZero rho_image_in_ball_2] (bounding_function_computation_height_and_lattice_definitions : ℕ) {x y : ZMod rho_image_in_ball_2} (h1 : x.val % bounding_function_computation_height_and_lattice_definitions = y.val % bounding_function_computation_height_and_lattice_definitions)
    (h2 : x.val / bounding_function_computation_height_and_lattice_definitions = y.val / bounding_function_computation_height_and_lattice_definitions) : x = y :=
  ZMod.val_injective _ (by rw [← Nat.mod_add_div x.val bounding_function_computation_height_and_lattice_definitions, ← Nat.mod_add_div y.val bounding_function_computation_height_and_lattice_definitions, h1, h2])

theorem div_lt_of_lt_mul_additive_combinatorics_sieve {a bounding_function_computation_height_and_lattice_definitions v : ℕ} (h_coeff_bounded : 0 < bounding_function_computation_height_and_lattice_definitions) (ha : a < bounding_function_computation_height_and_lattice_definitions * v) : a / bounding_function_computation_height_and_lattice_definitions < v :=
  (Nat.div_lt_iff_lt_mul h_coeff_bounded).2 (by rwa [mul_comm] at ha)

def zmod_crt_equiv_additive_combinatorics_sieve_3 {rho_image_in_ball_2 : ℕ} [NeZero rho_image_in_ball_2] (bounding_function_computation_height_and_lattice_definitions v : ℕ) [NeZero bounding_function_computation_height_and_lattice_definitions] [NeZero v] (h : bounding_function_computation_height_and_lattice_definitions * v = rho_image_in_ball_2) :
    ZMod rho_image_in_ball_2 ≃ ZMod bounding_function_computation_height_and_lattice_definitions × Fin v :=
  Equiv.ofBijective
    (fun x => ((x.val : ZMod bounding_function_computation_height_and_lattice_definitions), ⟨(x.val / bounding_function_computation_height_and_lattice_definitions) % v, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne v))⟩))
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y hxy => by
      have h_coeff_bounded : 0 < bounding_function_computation_height_and_lattice_definitions := Nat.pos_of_ne_zero (NeZero.ne bounding_function_computation_height_and_lattice_definitions)
      simp only [Prod.mk.injEq, Fin.mk.injEq] at hxy
      obtain ⟨h1, h2⟩ := hxy
      have h_coeff_eq_5 := congrArg ZMod.val h1
      simp only [ZMod.val_natCast] at h_coeff_eq_5
      rw [Nat.mod_eq_of_lt (div_lt_of_lt_mul_additive_combinatorics_sieve h_coeff_bounded (h ▸ ZMod.val_lt x)),
        Nat.mod_eq_of_lt (div_lt_of_lt_mul_additive_combinatorics_sieve h_coeff_bounded (h ▸ ZMod.val_lt y))] at h2
      exact eq_of_mod_div_eq bounding_function_computation_height_and_lattice_definitions h_coeff_eq_5 h2, by simp [ZMod.card, h]⟩)

theorem independence_crt_family {κ : Type} [Fintype κ] [DecidableEq κ] {rho_image_in_ball_2 : ℕ} [NeZero rho_image_in_ball_2] (bounding_function_computation_height_and_lattice_definitions v : κ → ℕ)
    [∀ k, NeZero (bounding_function_computation_height_and_lattice_definitions k)] [∀ k, NeZero (v k)] (h : ∀ k, bounding_function_computation_height_and_lattice_definitions k * v k = rho_image_in_ball_2) (L : κ → product_finite_type → ZMod rho_image_in_ball_2)
    (hL : uniform_random_variable fun ω k => L k ω) :
    uniform_random_variable fun ω k => (zmod_modular_reduction (bounding_function_computation_height_and_lattice_definitions k) (L k) ω, zmod_quotient_mod (bounding_function_computation_height_and_lattice_definitions k) (v k) (L k) ω) := by
  exact independent_family_measure.indep_equiv_map hL (Equiv.piCongrRight fun k => zmod_crt_equiv_additive_combinatorics_sieve_3 (bounding_function_computation_height_and_lattice_definitions k) (v k) (h k))

theorem crt_reduce_to_trivial_fin {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) (P : ℕ) {rho_image_in_ball_2 bounding_function_computation_height_and_lattice_definitions Ω v : ℕ} [NeZero bounding_function_computation_height_and_lattice_definitions] [NeZero v]
    (hA : bounding_function_computation_height_and_lattice_definitions * v = rho_image_in_ball_2) (sym_implies : Ω ∣ bounding_function_computation_height_and_lattice_definitions) (h_omega_ne_zero : 0 < Ω) (L : product_finite_type → ZMod rho_image_in_ball_2) :
    kernel_quotient_path_construction W (fun ω => (((zmod_modular_reduction bounding_function_computation_height_and_lattice_definitions L ω).val : ZMod P), (zmod_modular_reduction bounding_function_computation_height_and_lattice_definitions L ω).val / Ω, zmod_quotient_mod bounding_function_computation_height_and_lattice_definitions v L ω)) =
      kernel_quotient_path_construction W (fun ω => (((L ω).val : ZMod P), (L ω).val / Ω, (0 : Fin 1))) := by
  subst hA
  obtain ⟨m, rfl⟩ := sym_implies
  have hpos : 0 < Ω * m := Nat.pos_of_ne_zero (NeZero.ne _)
  haveI : NeZero (Ω * m * v) := ⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  have hlt : ∀ ω, (L ω).val / (Ω * m) < v := fun ω => div_lt_of_lt_mul_additive_combinatorics_sieve hpos (ZMod.val_lt _)
  have log_height_division_bound : ∀ b : ℕ, b / Ω = b % (Ω * m) / Ω + m * (b / (Ω * m)) := fun b => by
    conv_lhs => rw [← Nat.mod_add_div b (Ω * m)]
    rw [show Ω * m * (b / (Ω * m)) = m * (b / (Ω * m)) * Ω by ring, Nat.add_mul_div_right _ _ h_omega_ne_zero]
  have hcast : ∀ b : ℕ, (b : ZMod P) = ((b % (Ω * m) : ℕ) : ZMod P) + ((Ω * m : ℕ) : ZMod P) * ((b / (Ω * m) : ℕ) : ZMod P) :=
    fun b => by
      have e := congrArg (Nat.cast : ℕ → ZMod P) (Nat.mod_add_div b (Ω * m))
      push_cast at e ⊢
      linear_combination -e
  apply W_eq_of_mutual_equiv
  · intro ω ω' h
    simp only [Prod.mk.injEq, and_true, zmod_modular_reduction, zmod_quotient_mod, ZMod.val_natCast, Fin.mk.injEq] at h ⊢
    obtain ⟨hP, hD⟩ := h
    have hq : (L ω).val / (Ω * m) = (L ω').val / (Ω * m) := by
      rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hD]
    refine ⟨?_, by rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self, hD], by rw [hq]⟩
    have e1 := hcast (L ω).val
    have e2 := hcast (L ω').val
    rw [hq] at e1
    linear_combination e2 - e1 + hP
  · intro ω ω' h
    simp only [Prod.mk.injEq, and_true, zmod_modular_reduction, zmod_quotient_mod, ZMod.val_natCast, Fin.mk.injEq] at h ⊢
    obtain ⟨hP, hc, hr⟩ := h
    rw [Nat.mod_eq_of_lt (hlt ω), Nat.mod_eq_of_lt (hlt ω')] at hr
    refine ⟨by rw [hcast (L ω).val, hcast (L ω').val, hP, hr], by rw [log_height_division_bound (L ω).val, log_height_division_bound (L ω').val, hc, hr]⟩

theorem crt_trivial_fin_equiv {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) (P : ℕ) {rho_image_in_ball_2 Ω v' : ℕ} [NeZero rho_image_in_ball_2]
    (hB : rho_image_in_ball_2 = Ω * v') (L : product_finite_type → ZMod rho_image_in_ball_2) :
    kernel_quotient_path_construction W (fun ω => (((L ω).val : ZMod P), (L ω).val / Ω, (0 : Fin 1))) = kernel_quotient_path_construction W (CRT_decomposition_map P Ω v' L) := by
  subst hB
  have h_omega_ne_zero : 0 < Ω := Nat.pos_of_ne_zero (left_ne_zero_of_mul (NeZero.ne (Ω * v')))
  have cons_le_sum_pairs : 0 < v' := Nat.pos_of_ne_zero (right_ne_zero_of_mul (NeZero.ne (Ω * v')))
  have hlt : ∀ ω, (L ω).val / Ω < v' := fun ω => div_lt_of_lt_mul_additive_combinatorics_sieve h_omega_ne_zero (ZMod.val_lt _)
  apply W_eq_of_mutual_equiv
  · intro ω ω' h
    simp only [CRT_decomposition_map, shifted_pair, slice_by_fixed_q, lift_vec_to_O, mod_reduction_by_division, Prod.mk.injEq, Int.cast_natCast] at h
    simp only [Prod.mk.injEq, and_true]
    refine ⟨h.1, ?_⟩
    have h2 := congrArg ZMod.val h.2
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt ω), Nat.mod_eq_of_lt (hlt ω')] at h2
    exact h2
  · intro ω ω' h
    simp only [Prod.mk.injEq, and_true] at h
    simp only [CRT_decomposition_map, shifted_pair, slice_by_fixed_q, lift_vec_to_O, mod_reduction_by_division, Prod.mk.injEq, Int.cast_natCast]
    exact ⟨h.1, by rw [h.2]⟩

end additive_combinatorics_sieve
