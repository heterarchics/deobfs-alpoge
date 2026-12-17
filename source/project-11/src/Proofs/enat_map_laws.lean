import Proofs.weight_sieve_bounds
import Proofs.lattice_norm_graph_bound
import Proofs.sieve_main_bounds
import Proofs.list_sum_perturbation_bounds

noncomputable section

namespace multivariate_polynomial_homogeneous.sieve_main_bounds
open entropy_decomposition_determinant bounded_height_framework
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula scale_params)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

section evaluation_continuity_factorization

variable {α β : Type}

private theorem enat_map_inf (g : α → β) (x y : boolean_formula α) : (x ⊓ y).map g = x.map g ⊓ y.map g := rfl

private theorem enat_map_sup (g : α → β) (x y : boolean_formula α) : (x ⊔ y).map g = x.map g ⊔ y.map g := rfl

private theorem enat_map_atom (g : α → β) (a : α) : (boolean_formula.atom a).map g = boolean_formula.atom (g a) := rfl

private theorem enat_map_sieve_main_bounds_2 (g : α → β) (x₀ : boolean_formula α) (l : List (boolean_formula α)) :
    (boolean_formula.infList x₀ l).map g = boolean_formula.infList (x₀.map g) (l.map (boolean_formula.map g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (boolean_formula.inf (y.map g)) ih

private theorem enat_map_sieve_main_bounds_3 (g : α → β) (x₀ : boolean_formula α) (l : List (boolean_formula α)) :
    (boolean_formula.supList x₀ l).map g = boolean_formula.supList (x₀.map g) (l.map (boolean_formula.map g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (boolean_formula.sup (y.map g)) ih

private theorem enat_bind_map {γ : Type} (g : α → boolean_formula β) (h : β → γ) (x : boolean_formula α) :
    (x.bind_2 g).map h = x.bind_2 fun a => (g a).map h :=
  boolean_formula.bind_bind_x _ _ _

end evaluation_continuity_factorization

section scale_params

variable {ι : Type} {dep : ι → ℕ} (s : scale_params) {V V' : Type} [Zero V] [Zero V'] (f : V → V')
  (hf : f 0 = 0)
include hf

private theorem dep_map_zero_component (a : G.step_data_module_map_teichmuller dep V) (ha : a.y = 0) :
    a.map f = (⟨0, a.s, a.t, a.β⟩ : G.step_data_module_map_teichmuller dep V') := by
  unfold G.step_data_module_map_teichmuller.map
  rw [ha, hf]

variable [Fintype ι] [DecidableEq ι]

private theorem dep_map_M :
    (G.scale_params.M dep s (V := V)).map (G.step_data_module_map_teichmuller.map f) = G.scale_params.M dep s (V := V') := by
  have h_free_lattice_eval : ∀ b, (G.scale_params.atom_meet dep s b : boolean_formula (G.step_data_module_map_teichmuller dep V)).map (G.step_data_module_map_teichmuller.map f) =
      G.scale_params.atom_meet dep s b := fun b =>
    congrArg₂ boolean_formula.inf (congrArg boolean_formula.atom (dep_map_zero_component f hf _ rfl))
      (congrArg boolean_formula.atom (dep_map_zero_component f hf _ rfl))
  unfold G.scale_params.M
  generalize (Finset.univ : Finset (G.partition_block dep)).toList = L
  cases L with
  | nil => exact congrArg boolean_formula.atom (dep_map_zero_component f hf _ rfl)
  | cons b l =>
    rw [enat_map_sieve_main_bounds_2, h_free_lattice_eval, List.map_map,
      show boolean_formula.map (G.step_data_module_map_teichmuller.map f) ∘ G.scale_params.atom_meet dep s = G.scale_params.atom_meet dep s from funext h_free_lattice_eval]

private theorem dep_map :
    (G.scale_params.computable_with_exp_bound dep s (V := V)).map (G.step_data_module_map_teichmuller.map f) = G.scale_params.computable_with_exp_bound dep s (V := V') := by
  unfold G.scale_params.computable_with_exp_bound
  rw [enat_map_inf, dep_map_M s f hf, enat_map_sieve_main_bounds_3, List.map_map, enat_map_atom,
    dep_map_zero_component f hf _ rfl]
  congr 2
  exact List.map_congr_left fun b _ => congrArg boolean_formula.atom (dep_map_zero_component f hf _ rfl)

private theorem dep_map_S {W : Type} (g : W → V) (a : bounded_height_framework.move_type ι W) :
    (G.scale_params.S dep s (G.map_3 g a)).map (G.step_data_module_map_teichmuller.map f) = G.scale_params.S dep s (G.map_3 (f ∘ g) a) := by
  cases a with
  | t z U θ =>
    simp only [G.map_3, G.scale_params.S]
    rw [enat_map_sup, enat_map_inf, dep_map_M s f hf, dep_map s f hf, enat_map_atom]
    rfl
  | c ω γ =>
    simp only [G.map_3, G.scale_params.S]
    rw [enat_map_sup, enat_map_inf, dep_map_M s f hf, dep_map s f hf, enat_map_atom,
      dep_map_zero_component f hf _ rfl]
    rfl

end scale_params

theorem eval_eq_map_eval_under_vanishing (T : bounded_height_framework.problem_data) (s : scale_params) (p : ℕ) [Fact p.Prime] [NeZero p]
    (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (ζ : measure_minkowski_constructions.greedy_basis_inductive W T.n) (σ : ℝ)
    (E : G.is_norm_on_R2 T.dep → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ)
    (hy' : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0) (b : Bool) (x : boolean_formula (bounded_height_framework.move_type
        T.ι T.V)) :
    G.eval_measure_bound s ζ E σ y' x =
      ((lift_family_sieve_main_bounds T s b x).map
        (G.step_data_module_map_teichmuller.map
            fun v : tagged_vertex T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n)))).eval
        (G.eval_step_bound ζ E σ) := by
  unfold G.eval_measure_bound lift_family_sieve_main_bounds
  rw [enat_bind_map]
  refine congrArg (boolean_formula.eval _) (congrArg (fun F => boolean_formula.bind_2 F x) (funext fun a => ?_))
  exact (dep_map_S s (fun v : tagged_vertex T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n)))
    (funext hy') (fun v => ((v, b) : tagged_vertex T)) a).symm

theorem y_prime_vanishes_mod_p_pow_n (T : bounded_height_framework.problem_data) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ)
    (e : T.V → T.ι → ℕ) (p : ℕ) (y' : T.V → T.ι → ℤ) (hT : T.problem_valid) (hV :
        bounded_height_framework.E.admissible_data_approximation_framework_3 T Q J q y e)
    (hy' : ∀ v, bounded_height_framework.E.congruence_modulus_condition q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) (l : T.ι) :
    ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0 := by
  have h := hy' T.o l
  rw [hV.zero, hV.small T.o hT.zero] at h
  simp only [Pi.zero_apply, pow_zero, one_mul] at h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
  exact Int.modEq_zero_iff_dvd.1 h

private theorem set_membership_and_size_bounds_holds : set_membership_and_size_bounds :=
  main_implication_chain_proved_sieve_main_bounds eval_size_bound_under_sieve main_result_sieve_main_bounds true_branch_atom_membership_sieve_main_bounds_2 rule_K_decomposition_main_result
    rules_boundedness_proved

private theorem sieve_data_sieve_main_bounds.rel_distance_bound_between_maps {T : bounded_height_framework.problem_data} {s : scale_params} {m : ℕ}
    {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : sieve_data_sieve_main_bounds T s m dp w ε) (h : sieve_hypotheses_sieve_main_bounds T s m)
    (hε : 0 ≤ ε) (hw : 35 * m ^ 3 ≤ w) {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p}
    (ζ : measure_minkowski_constructions.greedy_basis_inductive W T.n) (σ : ℝ) (E : G.is_norm_on_R2 T.dep → probabilistic_independence_bounds.product_finite_type → ZMod (p ^
        T.n))
    (y' : T.V → T.ι → ℤ) (hy' : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0)
    (h_main_bound_2 : L.sieve_approximation_property_sieve_main_bounds T (sieve_test_list T s) ζ σ E
        (fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))))
    (b b' : Bool) (u u' : boolean_formula (bounded_height_framework.move_type T.ι T.V)) (h₁ : lift_family_sieve_main_bounds T s b u ∈ sieve_test_list T s)
    (h₂ : lift_family_sieve_main_bounds T s b u ⊓ lift_family_sieve_main_bounds T s b' u' ∈ sieve_test_list T s) :
    |valued_lattice.rel (L.eval_carrier_element T b u) (L.eval_carrier_element T b' u') -
        valued_lattice.rel (G.eval_measure_bound s ζ E σ y' u) (G.eval_measure_bound s ζ E σ y' u')| ≤ 2 * (w * ε) := by
  have log_height_upper_bound_height_bounds_and_monotonicity : ∀ x ∈ sieve_test_list T s, (expression_node_count x : ℝ) * ε ≤ w * ε := fun x hx =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast ((set_membership_and_size_bounds_holds T s m h).1 x hx).2.trans hw)
      hε
  rw [eval_eq_map_eval_under_vanishing T s p W ζ σ E y' hy' b u,
    eval_eq_map_eval_under_vanishing T s p W ζ σ E y' hy' b' u', two_mul]
  exact lattice_val_approximate_continuity _ _ _ _ _ _ ((h_main_bound_2 _ h₁).trans (log_height_upper_bound_height_bounds_and_monotonicity _ h₁)) ((h_main_bound_2 _ h₂).trans (log_height_upper_bound_height_bounds_and_monotonicity _ h₂))

theorem sieve_data_sieve_main_bounds.rule_application_rel_distance_bound {T : bounded_height_framework.problem_data} {s : scale_params} {m : ℕ}
    {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : sieve_data_sieve_main_bounds T s m dp w ε) (h : sieve_hypotheses_sieve_main_bounds T s m)
    (hε : 0 ≤ ε) (hw : 35 * m ^ 3 ≤ w) (p : ℕ) [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p)
    (ζ : measure_minkowski_constructions.greedy_basis_inductive W T.n) (σ : ℝ) (E : G.is_norm_on_R2 T.dep → probabilistic_independence_bounds.product_finite_type → ZMod (p ^
        T.n))
    (y' : T.V → T.ι → ℤ) (hy' : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0)
    (h_main_bound_2 : L.sieve_approximation_property_sieve_main_bounds T (sieve_test_list T s) ζ σ E
        (fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))))
    (r : bounded_height_framework.rule_2 T.ι T.V) (hr : r ∈ T.rules) :
    |valued_lattice.rel (L.eval_carrier_element T true r.S) (L.eval_carrier_element T false (r.K T.o)) -
        valued_lattice.rel (G.eval_measure_bound s ζ E σ y' r.S) (G.eval_measure_bound s ζ E σ y' (r.K T.o))| ≤ 2 * (w * ε)
            ∧
      ∀ f ∈ r.pl, |valued_lattice.rel (L.eval_carrier_element T true r.S) (L.eval_carrier_element T false f.P) -
          valued_lattice.rel (G.eval_measure_bound s ζ E σ y' r.S) (G.eval_measure_bound s ζ E σ y' f.P)| ≤ 2 * (w * ε) ∧
        |valued_lattice.rel (L.eval_carrier_element T true r.S) (L.eval_carrier_element T true (.atom (.t r.z {f.ϖ} r.θ))) -
          valued_lattice.rel (G.eval_measure_bound s ζ E σ y' r.S) (G.eval_measure_bound s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ)))| ≤
          2 * (w * ε) := by
  have hmem := (set_membership_and_size_bounds_holds T s m h).2.2 r hr
  have key := L.rel_distance_bound_between_maps h hε hw ζ σ E y' hy' h_main_bound_2
  exact ⟨key _ _ _ _ hmem.1 hmem.2.1, fun f hf =>
    ⟨key _ _ _ _ hmem.1 (hmem.2.2 f hf).1, key _ _ _ _ hmem.1 (hmem.2.2 f hf).2⟩⟩

end multivariate_polynomial_homogeneous.sieve_main_bounds
