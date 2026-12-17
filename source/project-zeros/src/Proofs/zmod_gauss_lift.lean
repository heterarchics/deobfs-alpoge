module

public import Proofs.diophantine_approximation_stability
import Proofs.crt_independence_lift
import Proofs.outer_measure_properties
import Proofs.independent_family_props
import Proofs.field_encoding_injectivity
import Proofs.reduction_map_monotonicity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.zmod_pair_lifting
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def lift_zmod_pair_to_top (E : main_structure_spectral_character_approximation L) (r : ℕ) (a : ZMod (E.P ^ r)) (h : ZMod (E.complement_power r)) : ZMod E.top :=
  ((a.val + E.P ^ r * h.val : ℕ) : ZMod E.top)

theorem lift_zmod_pair_val_eq (E : main_structure_spectral_character_approximation L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) [NeZero (E.P ^ r)]
    (a : ZMod (E.P ^ r)) (h : ZMod (E.complement_power r)) :
    (lift_zmod_pair_to_top E r a h).val = a.val + E.P ^ r * h.val := by
  have htop : E.P ^ r * E.complement_power r = E.top := by
    simp only [main_structure_spectral_character_approximation.complement_power, main_structure_spectral_character_approximation.top]; rw [← pow_add, Nat.add_sub_cancel' hr]
  have ha := ZMod.val_lt a
  have hh := ZMod.val_lt h
  have hlt : a.val + E.P ^ r * h.val < E.top := by
    rw [← htop]
    have : E.P ^ r * h.val + E.P ^ r ≤ E.P ^ r * E.complement_power r := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hh
    omega
  unfold lift_zmod_pair_to_top
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

theorem lift_zmod_pair_injective (E : main_structure_spectral_character_approximation L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) [NeZero (E.P ^ r)]
    {a a' : ZMod (E.P ^ r)} {h h' : ZMod (E.complement_power r)} (he : lift_zmod_pair_to_top E r a h = lift_zmod_pair_to_top E r a' h') :
    a = a' ∧ h = h' := by
  have boolean_component_weight := congrArg ZMod.val he
  rw [lift_zmod_pair_val_eq E hr, lift_zmod_pair_val_eq E hr] at boolean_component_weight
  have h_t_2 : 0 < E.P ^ r := Nat.pos_of_ne_zero (NeZero.ne _)
  have ha := ZMod.val_lt a
  have ha' := ZMod.val_lt a'
  have h1 : a.val = a'.val := by
    have := congrArg (· % E.P ^ r) boolean_component_weight
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] at this
    exact this
  have h2 : h.val = h'.val := by
    have := congrArg (· / E.P ^ r) boolean_component_weight
    simp only [Nat.add_mul_div_left _ _ h_t_2, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt ha', zero_add] at this
    exact this
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

theorem lift_zmod_pair_surjective (E : main_structure_spectral_character_approximation L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) [NeZero (E.P ^ r)]
    (z : ZMod E.top) : ∃ p : ZMod (E.P ^ r) × ZMod (E.complement_power r), lift_zmod_pair_to_top E r p.1 p.2 = z := by
  have htop : E.P ^ r * E.complement_power r = E.top := by
    simp only [main_structure_spectral_character_approximation.complement_power, main_structure_spectral_character_approximation.top]; rw [← pow_add, Nat.add_sub_cancel' hr]
  have h_t_2 : 0 < E.P ^ r := Nat.pos_of_ne_zero (NeZero.ne _)
  have hz := ZMod.val_lt z
  have log_height_division_bound : z.val / E.P ^ r < E.complement_power r := by
    rw [Nat.div_lt_iff_lt_mul h_t_2, mul_comm, htop]; exact hz
  refine ⟨(((z.val % E.P ^ r : ℕ) : ZMod (E.P ^ r)), ((z.val / E.P ^ r : ℕ) : ZMod (E.complement_power r))), ?_⟩
  apply ZMod.val_injective
  rw [lift_zmod_pair_val_eq E hr, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod, Nat.mod_eq_of_lt log_height_division_bound,
    Nat.mod_add_div]

theorem lift_family_surjective (E : main_structure_spectral_character_approximation L) {ν : Type} [Fintype ν] [DecidableEq ν] (r : ℕ) (hr : r ≤ ⌈E.Z ^ 5⌉₊)
    (Ê : ν → product_finite_type → vec_mod_q E.w.D (E.P ^ r)) {Γ : Type} [Fintype Γ] (V : product_finite_type → Γ)
    (h : uniform_random_variable (fun ω => ((fun i => Ê i ω), V ω))) :
    ∃ is_bounded_element_bounded_integer_matrix_constructions : ν → product_finite_type → vec_mod_q E.w.D E.top, uniform_random_variable (fun ω => ((fun i => is_bounded_element_bounded_integer_matrix_constructions i ω), V ω)) ∧ ∀ i, E.lift_to_power r (is_bounded_element_bounded_integer_matrix_constructions i) = Ê i := by
  classical
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  set option_fin4_bool_fin5 : product_finite_type → (ν → vec_mod_q E.w.D (E.P ^ r)) × Γ := fun ω => ((fun i => Ê i ω), V ω) with h_matrix_identity
  obtain ⟨H, hH, hind⟩ := sieve_data_structure_spectral_character_approximation.exists_independent_witness (fun _ : Unit => option_fin4_bool_fin5) (fun _ => h.1)
    (ν × E.w.D → ZMod (E.complement_power r))
  have aeval_injective : entropy_decomposition_determinant.probabilistic_independence_bounds.Indep option_fin4_bool_fin5 H := entropy_decomposition_determinant.probabilistic_independence_bounds.Indep.mono hind (fun ω ω' e => congrFun e ()) (sieve_projection_bounds.indep_self H)
  have hU := sieve_projection_bounds.indep_pair_uniform h hH aeval_injective
  have hbij : Function.Bijective (fun p : ((ν → vec_mod_q E.w.D (E.P ^ r)) × Γ) × (ν × E.w.D → ZMod (E.complement_power r)) =>
      (((fun i j => lift_zmod_pair_to_top E r (p.1.1 i j) (p.2 (i, j))) : ν → vec_mod_q E.w.D E.top), p.1.2)) := by
    constructor
    · rintro ⟨⟨a, v⟩, k⟩ ⟨⟨a', v'⟩, k'⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨he1, rfl⟩ := he
      have hij : ∀ i j, a i j = a' i j ∧ k (i, j) = k' (i, j) := fun i j =>
        lift_zmod_pair_injective E hr (congrFun (congrFun he1 i) j)
      exact Prod.ext (Prod.ext (funext fun i => funext fun j => (hij i j).1) rfl)
        (funext fun p => (hij p.1 p.2).2)
    · rintro ⟨x, v⟩
      refine ⟨⟨⟨fun i j => (lift_zmod_pair_surjective E hr (x i j)).choose.1, v⟩,
        fun p => (lift_zmod_pair_surjective E hr (x p.1 p.2)).choose.2⟩, ?_⟩
      simp only [Prod.mk.injEq, and_true]
      funext i j
      exact (lift_zmod_pair_surjective E hr (x i j)).choose_spec
  refine ⟨fun i ω j => lift_zmod_pair_to_top E r (Ê i ω j) (H ω (i, j)), ?_, fun i => ?_⟩
  · exact independent_family_measure.indep_equiv_map hU (Equiv.ofBijective _ hbij)
  · funext ω j
    have key : E.lift_to_power r (fun ω j => lift_zmod_pair_to_top E r (Ê i ω j) (H ω (i, j))) ω j =
        (((lift_zmod_pair_to_top E r (Ê i ω j) (H ω (i, j))).val : ℤ) : ZMod (E.P ^ r)) := by
      simp only [main_structure_spectral_character_approximation.lift_to_power, basis_repr_to_zmod, field_galois_approximation.main_construction_data_additive_combinatorics_sieve.twisted_module_map, basis_repr_rounding]
    rw [key, lift_zmod_pair_val_eq E hr, Int.cast_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
      add_zero, ZMod.natCast_zmod_val]

end spectral_character_approximation.main_structure_spectral_character_approximation.zmod_pair_lifting

end
