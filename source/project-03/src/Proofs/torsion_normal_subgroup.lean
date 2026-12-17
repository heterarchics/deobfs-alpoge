import Proofs.period_matrix_divisibility
import Proofs.valuation_ring_unfold
import Proofs.galois_lattice_liftability

open galois_stabilizer_arithmetic kz_exponential_property group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry sigma_decomposition_and_lattice Matrix Module
noncomputable section
namespace lattice_reindexing_linear_maps.galois_lattice_torsion

variable {K M L : intermediate_field_Q_galois_stabilizer_arithmetic} [NumberField K] [NumberField M] [NumberField L] {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ}
  {ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {g l : ℕ} {X : Ab M e ε (Fin g)} {π : pair_of_rational_vectors (Fin g) →+ kz_exponential_property.main_structure_unitary_approximation_setup A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → pair_of_rational_vectors n →ₗ[ℚ] pair_of_rational_vectors (Fin g)}

theorem torsion_normal_subgroup_existence {G C : Type} [Group G] [AddCommGroup C] (w : G →* AddMonoid.End C) {N c : ℕ}
    (f : {y : C | N • y = 0}.Finite) (h : {y : C | N • y = 0}.ncard ≤ c) : ∃ H : Subgroup G,
      H.Normal ∧ H.index ≠ 0 ∧ H.index ≤ c.factorial ∧ ∀ γ, γ ∈ H ↔ ∀ y, N • y = 0 → w γ y = y := by
  let S := {y : C | N • y = 0}
  have := f.fintype
  let a : G →* Function.End S :=
    { toFun γ y := ⟨w γ y, show N • _ = 0 by rw [← map_nsmul, show N • y.1 = 0 from y.2, map_zero]⟩
      map_one' := funext fun y => Subtype.ext (DFunLike.congr_fun w.map_one y.1)
      map_mul' γ δ := funext fun y => Subtype.ext (DFunLike.congr_fun (w.map_mul γ δ) y.1) }
  have k := Subgroup.index_ker a.toHomPerm
  refine ⟨a.toHomPerm.ker, inferInstance, k ▸ Nat.card_pos.ne', k ▸ (Subgroup.card_le_card_group _).trans
    (Nat.card_perm.trans_le (Nat.factorial_le h)), fun γ => ⟨fun q y o =>
      (congrArg Subtype.val (DFunLike.congr_fun (MonoidHom.mem_ker.1 q) (⟨y, o⟩ : S)) :), fun q => Equiv.ext fun y =>
        Subtype.ext (q _ y.2)⟩⟩

theorem scalar_action_divisibility_condition {A : galois_stabilizer_spec.proper_integral_group_object_galois_stabilizer_arithmetic K} {m : ℕ}
    (h : ∀ (w : galois_stabilizer_spec.rule_entry K) (E : galois_stabilizer_spec.padic_data w), m < E.p → galois_stabilizer_spec.valuation_derivative_bound_linear_recurrence_and_polynomial_bounds A w) :
    trivial_action_mod_p (fun (γ : stabilizer_of_intermediate_field K) (P : kz_exponential_property.main_structure_unitary_approximation_setup (pair_to_fin2 A)) => γ • P) m := by
  intro p _ i γ lt f N y n z
  let E : padic_data (padic_norm_roots_of_unity.height_one_ideal (i.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))) := ⟨p, i, fun _ => Iff.rfl⟩
  exact h _ ⟨p, i, E.above⟩ lt γ ⟨⟨p, i, E.above⟩, f⟩ N y
    (fun c => n (Int.natCast_dvd_natCast.1 ((E.divisibility_iff_dvd N).1 c))) z

end lattice_reindexing_linear_maps.galois_lattice_torsion

end
