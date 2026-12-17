import Proofs.bivariate_interp_poly
import Proofs.adelic_volume_bounds

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding.combined_volume_place_bound

open Module reduced_basis_valuation IntermediateField special_subvariety_dynamical_conjectures scheme_height_bounds scheme_height_bounds.matrix_step_function_data_structure scheme_height_bounds.ultraproduct_transfer_framework interp_poly_box_grid scheme_height_bounds.main_arithmetic_geometry_results.pairing_pattern_structure
open scoped Classical

abbrev partition_block (r M : ℕ) : Type := Fin r × Fin M ⊕ Fin r × Fin M

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {r M : ℕ}

def Dual (X : Frame k K) (Q : Fin M → valuation_subring_data_reduced_basis_valuation k K) (w : ℕ) (σ : Fin r → Fin M) (A : partition_block r M → k) (f : Fin r → K) :
    Prop := dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 X w f ∧ (∀ t : Fin r × Fin r, A (.inl (t.1, σ t.2)) = (if t.1 = t.2 then 1 else 0 : ℕ)) ∧
  (∀ t, A (.inl t) = (Q t.2).val (f t.1)) ∧ ∀ t, A (.inr t) = (Q t.2).val (X.D (f t.1))

variable {X : Frame k K} {Q : Fin M → valuation_subring_data_reduced_basis_valuation k K} {w : ℕ} {σ : Fin r → Fin M} {A A' : partition_block r M → k} {f f' : Fin r → K}

theorem Dual.stdBasis_x (h : Dual X Q w σ A f) : (exponential_weight_set Q f).submatrix id σ = 1 := by
  ext i j
  refine (h.2.2.1 (i, σ j)).symm.trans ((h.2.1 (i, j)).trans ?_)
  simp [Matrix.one_apply]

variable [alg_closed_char_zero_with_transcendental_ext k K] {s L : ℕ} {b : Fin s → k} (hb : tower_solution X b) (hw : 0 < w) (hL : approximation_conditions_one_point_action_gl_transform X s w L)
  (hQ : Set.range Q = clamped_quantized_step X b L)
include hb hw hL hQ

theorem Dual.unique_2 (proj_omega_action : injective_nonzero_galois_stable) (h : Dual X Q w σ A f) (h' : Dual X Q w σ A' f') : A = A' := by
  choose g hg using fun i => (Submodule.mem_span_range_iff_exists_fun k).1 (h.1.2 ▸ dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 h'.1 i)
  have e := ((proj_omega_action k K X s b hb L w M Q r f hw hL hQ (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 h.1)).2.1 r (.of g)).1
  simp only [Matrix.of_apply, hg] at e
  have e1 : Matrix.of g = 1 := by
    rw [← h'.stdBasis_x, e, Matrix.submatrix_mul _ _ id id σ Function.bijective_id, h.stdBasis_x]
    simp
  obtain rfl : f = f' := funext fun i => by
    have this (j : Fin r) : g i j = if i = j then 1 else 0 := (congrFun (congrFun e1 i) j).trans Matrix.one_apply
    simp [← hg i, this]
  funext t
  rcases t with t | t
  exacts [(h.2.2.1 t).trans (h'.2.2.1 t).symm, (h.2.2.2 t).trans (h'.2.2.2 t).symm]

theorem exists_map_global (no : matrix_step_function_data_structure.sub_equiv_mapped_inductive) (h : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 X w f) : ∃ (σ : Fin r → Fin M) (A : partition_block r M → k) (f : Fin r → K),
    Dual X Q w σ A f := by
  obtain ⟨σ, f, h1, h2⟩ := (no k K X s b hb L w M Q r f hw hL hQ (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 h) h).1
  refine ⟨σ, Sum.elim (fun t => (Q t.2).val (f t.1)) fun t => (Q t.2).val (X.D (f t.1)), f, h1, fun t => ?_,
    fun _ => rfl, fun _ => rfl⟩
  refine (congrFun (congrFun h2 t.1) t.2).trans ?_
  simp [Matrix.one_apply]

omit hb hL hQ in
theorem Dual.lift (sp : ultraproduct_transfer_framework.entropy_admissibility) {k' K' : Type} [Field k'] [Field K'] [Algebra k' K'] [alg_closed_char_zero_with_transcendental_ext k' K']
    {φ : k →+* k'} {j : K →+* K'} {X' : Frame k' K'} {pl : valuation_subring_data_reduced_basis_valuation k K → valuation_subring_data_reduced_basis_valuation k' K'} (hx : X'.x = j X.x)
    (hl : structure_good_function (pure () : Ultrafilter Unit) (F := fun _ => K') (fun _ => φ) fun _ => j)
    (hσ : ideal_transfer_structure (pure () : Ultrafilter Unit) (F := fun _ => K') (fun _ => φ) (fun _ => j) fun _ => pl)
    (hg : 2 ≤ genus_2 k K) (h : Dual X Q w σ A f) :
    Dual X' (fun i => pl (Q i)) w σ (fun t => φ (A t)) fun i => j (f i) := by
  have val (P) (u : K) : (pl P).val (j u) = φ (P.val u) := (hσ.val P u).exists.choose_spec
  have shift_deriv (u : K) : X'.D (j u) = j (X.D u) := by
    have : X'.D (j u) = j (X.D u) * X'.D (j X.x) :=
      (sp.deriv _ _ _ _ _ _ _ _ hl X (fun _ => X'.D) u).exists.choose_spec
    rwa [← hx, X'.hD, mul_one] at this
  exact ⟨((sp.triple_from_pair _ _ _ _ _ _ _ _ hl X (fun _ => X') _ (.of_forall fun _ => hx) hσ w).2 hg hw r f
    h.1).exists.choose_spec,
      fun t => by simp only [h.2.1 t, map_natCast], fun t => by simp only [h.2.2.1 t, val],
      fun t => by simp only [h.2.2.2 t, shift_deriv, val]⟩

end

theorem dual_family_exists (perturbation_weight : main_hypotheses_bundle_transcendence_main_implications) (wl : main_transfer_properties) {Γ : reduction_problem_data} {C X s b} {r M : Γ.P → ℕ} (w : ℕ) {A Q}
    (σ : ∀ π, Fin (r π) → Fin (M π)) (h : frame_data_structure_transcendence_main_implications Γ C X s b) (hr : admissible_growth r) (hM : admissible_growth M)
    (hA : is_section_with_fiber Γ (fun π => partition_block (r π) (M π)) A) (hQ : vanishes_with_type Γ C (fun π => Fin (M π)) Q) :
    norm_decomposition Γ fun π x => ∃ f, Dual (X π x) (Q π x) w (σ π) (A π x) f := by
  obtain ⟨g, tg, hg⟩ := perturbation_weight.fn.base_degree_dominates_2 h.cur
  obtain ⟨e, cartan_element_bracket_action, he⟩ := h.x.1
  refine perturbation_weight.fn.ex (W := fun π => Fin (r π)) (R := fun π x f => Dual (X π x) (Q π x) w (σ π) (A π x) f)
    (fun π => w * (2 * g π + 2 * e π)) h.cur (by fun_prop) (fun π x f hf => ⟨f, fun i => ?_, hf⟩) fun Γ' ρ f hf => ?_
  · refine ((perturbation_weight.form ℂ _).form _ w _ (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 hf.1 i)).trans ?_
    have := hg π x
    have := he π x
    gcongr
  have p := pull h ρ
  have fr := uniform_measure_bound.fin (hr.comp ρ.chain_from_atTop_convergence)
  have quadratic_form_expr := uniform_measure_bound.fin (hM.comp ρ.chain_from_atTop_convergence)
  refine perturbation_weight.defs.and (wl.basis p (.const w) (hr.comp ρ.chain_from_atTop_convergence) hf) (perturbation_weight.defs.and
    (perturbation_weight.defs.h_defs_field (fr.finprod_2 fr) fun Γ'' υ t => perturbation_weight.cutoff_function_def.eq ((hA.pull ρ).forget_2 υ fun π => .inl ((t π).1, σ _ (t π).2))
      (perturbation_weight.cutoff_function_def.nat ((admissible_growth.const 1).weight_dominate fun π => by split_ifs <;> simp)))
    (perturbation_weight.defs.and (product_type_evaluation_identity perturbation_weight p.cur fr quadratic_form_expr (sub_2 (hA.pull ρ) fun _ t => .inl t) (hQ.pull ρ) hf)
      (product_type_evaluation_identity perturbation_weight (f := fun π x i => (X _ (ρ.pt x)).D (f π x i)) p.cur fr quadratic_form_expr (sub_2 (hA.pull ρ) fun _ t => .inr t)
        (hQ.pull ρ) (bounded_and_interpolates_with_type.intro fun Γ'' υ i => perturbation_weight.fn.shift_deriv (p.cur.pull υ) (p.x.pull υ) (hf.forget_2 υ i)))))

structure sieve_parameter_conditions where
  (g n N s M : ℕ)
  ε : ℝ
  σ₁ : Fin g → Fin M
  σ₂ : Fin (dim g 2) → Fin M
  σ₃ : Fin (dim g 7) → Fin M
  σ₄ : Fin (dim g 17) → Fin M

instance : has_nat_size sieve_parameter_conditions := ⟨fun π => π.g + π.n + π.N + π.s + π.M + sz π.ε⁻¹⟩

theorem dual_problem_data_size_eq (π : sieve_parameter_conditions) : sz π = π.g + π.n + π.N + π.s + π.M + sz π.ε⁻¹ := rfl

theorem chain_from_atTop_convergence {P : Type} [has_nat_size P] {ρ : P → sieve_parameter_conditions} (h : admissible_growth ρ) : (admissible_growth fun π => (ρ π).g) ∧ (admissible_growth fun π => (ρ π).n) ∧
    (admissible_growth fun π => (ρ π).N) ∧ (admissible_growth fun π => (ρ π).s) ∧ (admissible_growth fun π => (ρ π).M) ∧ admissible_growth fun π => (ρ π).ε⁻¹ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact h.of_size_dominated fun π => by simp only [dual_problem_data_size_eq, size_nat_eq_self]; omega

abbrev tree_node_tree_pullback_submodule (π : sieve_parameter_conditions) : Type := (Box π.n ⊕ Fin π.s) ⊕ Fin π.M ⊕ (partition_block π.g π.M ⊕ partition_block (dim π.g 2) π.M) ⊕
  partition_block (dim π.g 7) π.M ⊕ partition_block (dim π.g 17) π.M

def identity_basis (π : sieve_parameter_conditions) : matrix_system_data (tree_node_tree_pullback_submodule π) π.g π.s π.M := ⟨fun i => .inl (.inr i), fun j => .inr (.inl j),
  .of fun i j => .inr (.inr (.inl (.inl (.inl (i, j))))), .of fun i j => .inr (.inr (.inl (.inr (.inl (i, j))))),
  .of fun i j => .inr (.inr (.inr (.inl (.inl (i, j))))), .of fun i j => .inr (.inr (.inr (.inl (.inr (i, j))))),
  .of fun i j => .inr (.inr (.inr (.inr (.inl (i, j)))))⟩

section
variable (π : sieve_parameter_conditions) {k K : Type} [Field k] [Field K] [Algebra k K] (y : tree_node_tree_pullback_submodule π → k) (X : Frame k K)

def decays_at_infinity_with_integrable_weight (Q : Fin π.M → valuation_subring_data_reduced_basis_valuation k K) : Prop :=
  frame_point_condition X (fun i => y (.inl (.inr i))) (33 * π.N ^ 2) (fun j => y (.inr (.inl j))) Q ∧
    (∃ f, Dual X Q 1 π.σ₁ (fun t => y (.inr (.inr (.inl (.inl t))))) f) ∧
    (∃ f, Dual X Q 2 π.σ₂ (fun t => y (.inr (.inr (.inl (.inr t))))) f) ∧
    (∃ f, Dual X Q 7 π.σ₃ (fun t => y (.inr (.inr (.inr (.inl t))))) f) ∧
    ∃ f, Dual X Q 17 π.σ₄ (fun t => y (.inr (.inr (.inr (.inr t))))) f

variable {π y X}

theorem submodule_family_from_aux {s N : ℕ} (h : degree_2 X + s ≤ N) : approximation_conditions_one_point_action_gl_transform X s 32 (33 * N ^ 2) :=
  le_trans (existence_bound_main_conjecture_and_valuation_frame h 32).1 (by nlinarith [Nat.le_mul_self N])

theorem decays_at_infinity_with_integrable_weight.quotient_dist_eq_when_additive {z e Q} (hf : frame_branch_basis_condition π.g 2 2 π.N π.N z X (fun i => y (.inl (.inr i))) e) (h : decays_at_infinity_with_integrable_weight π y X Q) :
    ∃ D : frame_data_structure_frame_volume_and_valuation_bounds k K π.g π.s π.M, D.frame_data_conditions (33 * π.N ^ 2) ∧ (identity_basis π).map y = D.local_factor_poly ∧ D.X = X := by
  obtain ⟨h0, ⟨f₁, h₁⟩, ⟨f₂, h₂⟩, ⟨f₃, h₃⟩, f₄, h₄⟩ := h
  refine ⟨⟨X, _, Q, f₁, f₂, f₃, f₄⟩, ⟨hf.low.1, hf.genus_2, hf.branch, h0.1, submodule_family_from_aux hf.card, h₁.1, h₂.1, h₃.1, h₄.1⟩, ?_, rfl⟩
  simp only [identity_basis, matrix_system_data.map, frame_data_structure_frame_volume_and_valuation_bounds.local_factor_poly, matrix_system_data.mk.injEq, true_and]
  exact ⟨funext h0.2, Matrix.ext fun i j => h₁.2.2.1 (i, j), Matrix.ext fun i j => h₂.2.2.1 (i, j),
    Matrix.ext fun i j => h₃.2.2.1 (i, j), Matrix.ext fun i j => h₃.2.2.2 (i, j), Matrix.ext fun i j => h₄.2.2.1 (i, j)⟩

end

def lift_chain_structure (π : sieve_parameter_conditions) (y : tree_node_tree_pullback_submodule π → ℂ) (C : two_generator_field_structure) : Prop := ∃ X e,
  frame_branch_basis_condition π.g 2 2 π.N π.N C.z X (fun i => y (.inl (.inr i))) e ∧ ∃ Q, decays_at_infinity_with_integrable_weight π y X Q

theorem global_solution_from_local (perturbation_weight : main_hypotheses_bundle_transcendence_main_implications) (wl : main_transfer_properties) (Γ : reduction_problem_data) (ρ : Γ.P → sieve_parameter_conditions) (y : ∀ π, Γ.X π → tree_node_tree_pullback_submodule (ρ π) → ℂ) (C)
    (h : admissible_growth ρ) (hy : is_section_with_fiber Γ (fun π => tree_node_tree_pullback_submodule (ρ π)) y) (hC : transcendental_extension_transcendental_valuation_approximation_2 Γ C) :
    norm_decomposition Γ fun π x => lift_chain_structure (ρ π) (y π x) (C π x) := by
  obtain ⟨hg, -, hN, hs, hM, -⟩ := chain_from_atTop_convergence h
  refine wl.forcing_parametrized_solution_with_property (n₀ := fun _ => 2) (n₁ := fun _ => 2) (R := fun π x X _ => ∃ Q, decays_at_infinity_with_integrable_weight (ρ π) (y π x) X Q) hC hs
    (sub_2 hy fun _ i => .inl (.inr i)) hg (.const 2) (.const 2) hN fun Γ' τ X e hX he _ => ?_
  have p : frame_data_structure_transcendence_main_implications Γ' (τ.pull_2 C) X _ _ := ⟨hC.pull τ, hX, hs.comp τ.chain_from_atTop_convergence, sub_2 (hy.pull τ) fun _ i => .inl (.inr i)⟩
  refine perturbation_weight.pl.ex p.cur (.fin (hM.comp τ.chain_from_atTop_convergence)) fun Γ'' υ Q hQ => ?_
  have t := τ.chain_from_atTop_convergence.comp υ.chain_from_atTop_convergence
  have hy' := (hy.pull τ).pull υ
  have p' := pull p υ
  have d (w : ℕ) := (admissible_growth.const (2 * w - 1)).mul (admissible_growth.sub_2 (g := fun _ => 1) (hg.comp t))
  exact perturbation_weight.defs.and (bounded_evaluation_composition perturbation_weight wl p' ((admissible_growth.const 33).mul ((hN.comp t).pow (.const 2))) (hM.comp t)
    (sub_2 hy' fun _ j => .inr (.inl j)) hQ) <| perturbation_weight.defs.and
    (dual_family_exists perturbation_weight wl 1 _ p' (hg.comp t) (hM.comp t) (sub_2 hy' fun _ t => .inr (.inr (.inl (.inl t)))) hQ) <| perturbation_weight.defs.and
    (dual_family_exists perturbation_weight wl 2 _ p' (d 2) (hM.comp t) (sub_2 hy' fun _ t => .inr (.inr (.inl (.inr t)))) hQ) <| perturbation_weight.defs.and
    (dual_family_exists perturbation_weight wl 7 _ p' (d 7) (hM.comp t) (sub_2 hy' fun _ t => .inr (.inr (.inr (.inl t)))) hQ)
    (dual_family_exists perturbation_weight wl 17 _ p' (d 17) (hM.comp t) (sub_2 hy' fun _ t => .inr (.inr (.inr (.inr t)))) hQ)

theorem local_solution_implies_global (proj_omega_action : injective_nonzero_galois_stable) (reflection_fixes_v : countability_condition) (π : sieve_parameter_conditions) (C : two_generator_field_structure) : thin_condition .inl fun y => lift_chain_structure π y C := fun c => by
  have one (X : Frame ℂ C.K) (Q) : {y | (∃ e, frame_branch_basis_condition π.g 2 2 π.N π.N C.z X (fun i => c (.inr i)) e) ∧ decays_at_infinity_with_integrable_weight π y X Q ∧
      y ∘ .inl = c}.Subsingleton := by
    rintro y ⟨⟨e, hf⟩, ⟨h0, ⟨_, h₁⟩, ⟨_, h₂⟩, ⟨_, h₃⟩, _, h₄⟩, rfl⟩ y' ⟨-, ⟨k_nonneg, ⟨_, h₁'⟩, ⟨_, h₂'⟩, ⟨_, h₃'⟩, _, witness_6⟩, hc⟩
    have proper_subgroup_existence := submodule_family_from_aux hf.card
    funext v
    rcases v with t | t | (t | t) | t | t
    exacts [(congrFun hc t).symm, (h0.2 t).trans (k_nonneg.2 t).symm,
      congrFun (h₁.unique_2 hf.branch (by omega) (proper_subgroup_existence.mono (by omega)) h0.1 proj_omega_action h₁') t,
      congrFun (h₂.unique_2 hf.branch (by omega) (proper_subgroup_existence.mono (by omega)) h0.1 proj_omega_action h₂') t,
      congrFun (h₃.unique_2 hf.branch (by omega) (proper_subgroup_existence.mono (by omega)) h0.1 proj_omega_action h₃') t,
      congrFun (h₄.unique_2 hf.branch (by omega) (proper_subgroup_existence.mono (by omega)) h0.1 proj_omega_action witness_6) t]
  refine ((reflection_fixes_v ℂ C.K C.z π.g 2 2 π.N π.s).1.biUnion fun X _ =>
    (product_card_le_n (clamped_quantized_step X (fun i => c (.inr i)) (33 * π.N ^ 2)) π.M).biUnion fun Q _ => (one X Q).countable).mono ?_
  rintro y ⟨⟨X, e, h1, Q, h2⟩, rfl⟩
  obtain ⟨j, l, l', -, -, hx⟩ := h1.x
  exact Set.mem_biUnion (x := X) ⟨j, l, l', hx⟩ (Set.mem_biUnion (x := Q) h2.1.1 ⟨⟨e, h1⟩, h2, rfl⟩)

end bounded_height_framework.algebraic_independence_bounding.combined_volume_place_bound
