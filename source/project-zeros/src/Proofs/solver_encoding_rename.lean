module
public import Proofs.pigeonhole_encoding_bound

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.theory_with_continuous_lub
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.sub_base_case

variable {J P P' C Kv kv_type I : Type} [Fintype J] {s b T : ℕ}

section
variable {O G : Type} {Ψ : O → Option (G × P)} (ρ : P ↪ P')

def rename (Ψ : O → Option (G × P)) (o : O) : Option (G × P') := (Ψ o).map (Prod.map id ρ)

lemma rename_output_characterization {o : O} {g : G} {p' : P'} : rename ρ Ψ o = some (g, p') ↔ ∃ p, Ψ o = some (g, p) ∧ ρ p = p' := by
  rcases h : Ψ o with _ | ⟨g', p⟩ <;> simp [rename, h, and_comm, eq_comm]

lemma injective_on_some.rename (h : injective_on_some Ψ) : injective_on_some (rename ρ Ψ) := by
  rintro a b ⟨g, p'⟩ ha hb
  obtain ⟨p, hp, rfl⟩ := rename_output_characterization ρ |>.1 ha
  obtain ⟨p₂, hp₂, e⟩ := rename_output_characterization ρ |>.1 hb
  exact h a b _ hp (ρ.injective e ▸ hp₂)

variable [Fintype O] (v : O → F) (g : G)
lemma rename_evaluation_preserved (p : P) : cyclic_permutation (rename ρ Ψ) v (g, ρ p) = cyclic_permutation Ψ v (g, p) := by
  refine lookup_congr_of_equiv_keys fun o => ?_
  rw [rename_output_characterization]
  exact ⟨fun ⟨p₂, hp, e⟩ => ρ.injective e ▸ hp, fun hp => ⟨p, hp, rfl⟩⟩
lemma rename_unreachable_output_zero {p' : P'} (h : ¬ ∃ p, ρ p = p') : cyclic_permutation (rename ρ Ψ) v (g, p') = 0 :=
  lookup_none_eq_zero fun o e => h <| by obtain ⟨p, -, e⟩ := (rename_output_characterization ρ).1 e; exact ⟨p, e⟩
end

lemma parametric_solver_property.rename [Fintype P'] [Fintype C] [Fintype Kv] {good_function_structure_probabilistic_independence_bounds : (bool_vec T × J → C → F) → Prop}
    {Ψ : (bool_vec T × J → C → F) → bool_vec T × J → Option (bool_vec T × P)} (h : parametric_solver_property Kv s good_function_structure_probabilistic_independence_bounds Ψ) (ρ : P ↪ P') :
    parametric_solver_property Kv (s + card P' * (card C + card Kv)) good_function_structure_probabilistic_independence_bounds fun c => rename ρ (Ψ c) := by
  have hA := frobenius_power_apply.comp (f := fun (y : (J ⊕ P') × (C ⊕ Kv) → F) (i : (J ⊕ P) × (C ⊕ Kv)) => y (i.1.map id ρ, i.2)) h
    fun _ => Comp.depends_on_single_coord.block_to_move _
  have hB : expressible_by_small_circuit (card P' * (card C + card Kv)) fun y : (J ⊕ P') × (C ⊕ Kv) → F =>
      of_submodule (∀ i : P' × (C ⊕ Kv), (¬ ∃ p, ρ p = i.1) → y (.inr i.1, i.2) = 0) :=
    have hl (i : P' × (C ⊕ Kv)) := Comp.depends_on_single_coord.block_to_move (ι := (J ⊕ P') × (C ⊕ Kv)) (.inr i.1, i.2)
    degree_monotone_circuit_complexity_encoding (universal_quantifier_measure_bound fun i => measurable_ternary_op (hl i) (hl i) (hl i) fun a _ _ => (¬ ∃ p, ρ p = i.1) → a = 0) (by simp)
  refine approx_monotone_increasing (frobenius_power_apply.mul hA (frobenius_power_apply.loc hB)) le_rfl fun x => ?_
  rw [← truth_value_universal_product, ← truth_value_conjunction_multiplicative]
  congr 1
  simp only [Sum.map_inl, Sum.map_inr, id, and_assoc]
  refine propext (and_congr_right fun _ => ⟨fun H => ⟨fun g p r => by rw [H, rename_evaluation_preserved],
    fun g i hi => by rw [H, rename_unreachable_output_zero _ _ _ hi]⟩, fun H g p' r => ?_⟩)
  by_cases hp : ∃ p, ρ p = p'
  · obtain ⟨p, rfl⟩ := hp
    rw [H.1, rename_evaluation_preserved]
  · rw [H.2 g (p', r) hp, rename_unreachable_output_zero _ _ _ hp]

private def chosen_homomorphism (ε : kv_type ↪ I × Kv) (i : I) (y : (J × Fin b ⊕ (J ⊕ P) × kv_type) ⊕ P × Option (Fin b) → F) :
    (J ⊕ P) × (Option (Fin b) ⊕ Kv) → F
  | (.inl j, .inl t) => base_tag_true (fun k => y (.inl (.inl (j, k)))) t
  | (.inr p, .inl t) => y (.inr (p, t))
  | (a, .inr v) => Function.extend ε (fun w => y (.inl (.inr (a, w)))) 0 (i, v)

private lemma case_split_is_compilable [Nonempty P] (ε : kv_type ↪ I × Kv) (i : I) (c : (J ⊕ P) × (Option (Fin b) ⊕ Kv)) :
    Comp.depends_on_single_coord fun y => chosen_homomorphism (J := J) ε i y c := by
  rcases c with ⟨j | p, (_ | k) | v⟩
  · exact ⟨.inr (Classical.arbitrary _), fun _ => 1, fun _ => rfl⟩
  · exact Comp.depends_on_single_coord.block_to_move _
  · exact extend_compose_factorization (ι := (J × Fin b ⊕ (J ⊕ P) × kv_type) ⊕ P × Option (Fin b)) ε (fun w => .inl (.inr (.inl j, w))) (i, v)
  · exact Comp.depends_on_single_coord.block_to_move _
  · exact Comp.depends_on_single_coord.block_to_move _
  · exact extend_compose_factorization (ι := (J × Fin b ⊕ (J ⊕ P) × kv_type) ⊕ P × Option (Fin b)) ε (fun w => .inl (.inr (.inr p, w))) (i, v)

lemma parametric_solver_property.lift_bound_via_embedding [Fintype P] [Nonempty P] [Fintype I] [Nonempty I] {good_function_structure_probabilistic_independence_bounds : (bool_vec T × J → Option (Fin b) → F) → Prop}
    {Ψ : (bool_vec T × J → Option (Fin b) → F) → bool_vec T × J → Option (bool_vec T × P)} (h : parametric_solver_property Kv s good_function_structure_probabilistic_independence_bounds Ψ)
    (ε : kv_type ↪ I × Kv) : expressible_by_small_shifted_circuit (card P * (b + 1) + card I * s) fun x : bool_vec T → J × Fin b ⊕ (J ⊕ P) × kv_type → F =>
      of_submodule (good_function_structure_probabilistic_independence_bounds (fun o => base_tag_true fun t => x o.1 (.inl (o.2, t))) ∧ ∀ g p v, x g (.inr (.inr p, v)) =
        cyclic_permutation (Ψ fun o => base_tag_true fun t => x o.1 (.inl (o.2, t))) (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)) := by
  have cubic_diophantine_bound_for_helper_fn := finite_conjunction_bound (I := I) fun i => frobenius_power_apply.comp (f := chosen_homomorphism ε i) h (case_split_is_compilable ε i)
  refine approx_monotone_increasing (eliminate_auxiliary_type cubic_diophantine_bound_for_helper_fn (fun x g pt => cyclic_permutation (Ψ fun o => base_tag_true fun t => x o.1 (.inl (o.2, t)))
    (fun o => base_tag_true (fun t => x o.1 (.inl (o.2, t))) pt.2) (g, pt.1)) fun x power_product_matrix => ?_) (by simp) fun _ => rfl
  simp only [chosen_homomorphism, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro H
    have i₀ : I := Classical.arbitrary I
    have hb : power_product_matrix = _ := funext fun g => funext fun pt => by simpa [chosen_homomorphism] using (H i₀).2 g pt.1 (.inl pt.2)
    refine ⟨hb, (H i₀).1, fun g p v => ?_⟩
    simpa [chosen_homomorphism, ε.injective.extend_apply] using (H (ε v).1).2 g p (.inr (ε v).2)
  · rintro ⟨rfl, hG, hq⟩ i
    refine ⟨hG, fun g p r => ?_⟩
    rcases r with t | u
    · simp
    · by_cases hu : ∃ v, ε v = (i, u)
      · obtain ⟨v, boolean_component_weight⟩ := hu
        simpa [chosen_homomorphism, ← boolean_component_weight, ε.injective.extend_apply] using hq g p v
      · simp [Function.extend_apply' _ _ _ hu, quotient_shifted_product]

lemma sigma_type_embedding {J' : Type} [Fintype J'] {R : ℕ} (h : 3 * card J' ≤ R) :
    ∃ ρ : grid_index_bounds J J' ↪ J ⊕ Fin R, ∀ p s, ρ p = .inl s → p = .inl (.inl (.inl s)) := by
  have e : (J' ⊕ J') ⊕ J' ↪ Fin R :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by simp [Fintype.card_sum]; omega))
  refine ⟨(((Equiv.sumAssoc J J' J').sumCongr (Equiv.refl J')).trans (Equiv.sumAssoc _ _ _)).toEmbedding.trans
    (Function.Embedding.sumMap (Function.Embedding.refl J) e), fun p s hp => ?_⟩
  rcases p with ((j | a) | a) | a <;> simp_all [Function.Embedding.sumMap]

private lemma option_map_eq_default_weighted {O P : Type} [Fintype O] {φ : O → Option P} (h : ∀ o, φ o ≠ none) (d : P) (v : O → F)
    (p : P) : cyclic_permutation φ v p = quotient_shifted_product (fun _ => 1) (fun o => (φ o).getD d) v p := by
  refine Finset.sum_congr rfl fun o _ => ?_
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (h o)
  simp [ha]

private lemma combined_card_bound {c q N R b v w : ℕ} (hR : R ≤ N) (hbw : b + 1 ≤ w) (hq : 1 ≤ q ^ 2) (norm_sq_bound_6 : v / w * w ≤ v) :
    (N + R) * (b + 1) + (v / w + 1) * (c * q ^ 2 * N * w + (N + R) * (b + 1 + w)) ≤
      (3 * c + 6) * q ^ 2 * N * (v + w) :=
  calc (N + R) * (b + 1) + (v / w + 1) * (c * q ^ 2 * N * w + (N + R) * (b + 1 + w))
      ≤ 2 * N * w + (v / w + 1) * (c * q ^ 2 * N * w + 2 * N * (2 * w)) := by gcongr <;> omega
    _ = 2 * N * w + (v / w * w + w) * (N * (c * q ^ 2 + 4)) := by ring
    _ ≤ 2 * N * (v + w) + (v + w) * (N * (c * q ^ 2 + 4)) := by gcongr; omega
    _ = (v + w) * N * (c * q ^ 2 + 6) := by ring
    _ ≤ (v + w) * N * ((3 * c + 6) * q ^ 2) := by gcongr; nlinarith
    _ = (3 * c + 6) * q ^ 2 * N * (v + w) := by ring

theorem main_existence_theorem_solver_encoding_properties_3 {c₁ : ℕ} (hM : circuit_assignment_counting_property c₁) : ∃ c, ∀ (T B π q b R : ℕ), 0 < q → 0 < B → B ≤ 2 ^ b → b ≤ T →
    q * B * 2 ^ (T / 2 + 3) ≤ B * π → B * π ≤ 2 ^ T → c * (Nat.log 2 q + 1) * B * (B * π) ≤ q * R → R ≤ B * π →
    ∃ ψ : (bool_vec T × Fin B × Fin π → Fin b → F) → bool_vec T × Fin B × Fin π → bool_vec T × (Fin B × Fin π ⊕ Fin R),
      (∀ k, (∀ γ : Fin B, #{o | fin_function_fin_equiv_combinatorics (k o) = γ} ≤ (π + 1) * 2 ^ T) → (∀ o, fin_function_fin_equiv_combinatorics (k o) < B) →
        (ψ k).Injective ∧ ∀ o g p, ψ k o = (g, .inl p) → fin_function_fin_equiv_combinatorics (k o) = p.1) ∧
      ∀ (Kv : Type) [Fintype Kv],
        ∃ Θ : (bool_vec T → (Fin B × Fin π) × Fin b ⊕ (Fin B × Fin π ⊕ Fin B × Fin π ⊕ Fin R) × Kv → F) → valuation_and_derivative_properties,
        expressible_by_small_shifted_circuit (c * q ^ 2 * (B * π) * (card Kv + (T + 1) ^ 4)) Θ ∧ ∀ x, (∀ γ : Fin B,
          #{o : bool_vec T × Fin B × Fin π | fin_function_fin_equiv_combinatorics (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (π + 1) * 2 ^ T) →
          (∀ o : bool_vec T × Fin B × Fin π, fin_function_fin_equiv_combinatorics (fun t => x o.1 (.inl (o.2, t))) < B) →
          Θ x = of_submodule (∀ g p v, x g (.inr (.inr p, v)) = quotient_shifted_product (fun _ => 1) (ψ fun o t => x o.1 (.inl (o.2, t)))
            (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)) := by
  obtain ⟨c, hc⟩ := scaled_cardinality hM
  refine ⟨3 * c + 6, fun T B π q b R hq hB h_extra_bound_3 h_ball_bound_3 h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero => ?_⟩
  obtain ⟨J', _, good_function_structure_probabilistic_independence_bounds, Ψ, hJ', hk, hG⟩ := hc T B π q b hq hB h_extra_bound_3 h_ball_bound_3 h5 reduction_coordinate_height_dichotomy
  have hπ : 0 < π := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at h5; omega
  have valuation_compat_expansion : 3 * card J' ≤ R := by
    refine Nat.le_of_mul_le_mul_left ?_ hq
    calc q * (3 * card J') ≤ 3 * (c * (Nat.log 2 q + 1) * B * (B * π)) := by linarith
      _ = 3 * c * (Nat.log 2 q + 1) * B * (B * π) := by ring
      _ ≤ (3 * c + 6) * (Nat.log 2 q + 1) * B * (B * π) := by gcongr; omega
      _ ≤ q * R := h7
  have hR : 0 < R := Nat.pos_of_ne_zero fun h0 => by
    subst h0
    have : 0 < (3 * c + 6) * (Nat.log 2 q + 1) * B * (B * π) := by positivity
    rw [Nat.mul_zero] at h7
    omega
  obtain ⟨ρ, hρ⟩ := sigma_type_embedding (J := Fin B × Fin π) valuation_compat_expansion
  let d : bool_vec T × (Fin B × Fin π ⊕ Fin R) := (0, .inr ⟨0, hR⟩)
  let ψ : (bool_vec T × Fin B × Fin π → Fin b → F) → bool_vec T × Fin B × Fin π → bool_vec T × (Fin B × Fin π ⊕ Fin R) :=
    fun k o => (rename ρ (Ψ fun o => base_tag_true (k o)) o).getD d
  have hsome : ∀ k : bool_vec T × Fin B × Fin π → Fin b → F, (∀ γ : Fin B, #{o | fin_function_fin_equiv_combinatorics (k o) = γ} ≤ (π + 1) * 2 ^ T) →
      (∀ o, fin_function_fin_equiv_combinatorics (k o) < B) → ∀ o, rename ρ (Ψ fun o => base_tag_true (k o)) o = some (ψ k o) := by
    intro k h1 h2 o
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp ((hk k h1 h2).2.2.1 o)
    simp [ψ, rename, ha]
  refine ⟨ψ, fun k h1 h2 => ⟨fun a a' e => ?_, fun o g p e => ?_⟩, fun Kv _ => ?_⟩
  · exact (hk k h1 h2).2.1.rename ρ a a' _ (hsome k h1 h2 a) (by rw [e]; exact hsome k h1 h2 a')
  · obtain ⟨p₀, h₀, h₀'⟩ := (rename_output_characterization ρ).1 (e ▸ hsome k h1 h2 o)
    obtain rfl := hρ p₀ p h₀'
    exact (hk k h1 h2).2.2.2 o g p h₀
  · have hw : 0 < (T + 1) ^ 4 := by positivity
    have hle : card Kv ≤ (card Kv / (T + 1) ^ 4 + 1) * (T + 1) ^ 4 := by
      have := Nat.div_add_mod (card Kv) ((T + 1) ^ 4)
      have := Nat.mod_lt (card Kv) hw
      nlinarith
    let ε : Kv ↪ Fin (card Kv / (T + 1) ^ 4 + 1) × Fin ((T + 1) ^ 4) :=
      (Fintype.equivFin Kv).toEmbedding.trans ((Fin.castLEEmb hle).trans finProdFinEquiv.symm.toEmbedding)
    have : NeZero B := ⟨hB.ne'⟩
    have : NeZero π := ⟨hπ.ne'⟩
    refine ⟨_, frobenius_power_apply.mono ((hG.rename ρ).lift_bound_via_embedding ε) ?_, fun x h1 h2 => ?_⟩
    · have hbw : b + 1 ≤ (T + 1) ^ 4 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (T + 1))
      have norm_sq_bound_6 := Nat.div_mul_le_self (card Kv) ((T + 1) ^ 4)
      have norm_inv_two_rat_le_one : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
      exact combined_card_bound z_sub_x_ne_zero hbw norm_inv_two_rat_le_one norm_sq_bound_6
    · have hk' := hk (fun o t => x o.1 (.inl (o.2, t))) h1 h2
      have alg_hom_result : ∀ (u : bool_vec T × Fin B × Fin π → F) gp, cyclic_permutation (rename ρ (Ψ fun o => base_tag_true fun t => x o.1 (.inl (o.2, t)))) u gp
          = quotient_shifted_product (fun _ => 1) (ψ fun o t => x o.1 (.inl (o.2, t))) u gp := fun u gp =>
        option_map_eq_default_weighted (fun o => by rw [hsome _ h1 h2 o]; simp) d u gp
      simp only [alg_hom_result]
      exact congrArg of_submodule (propext (and_iff_right hk'.1))

end
end entropy_decomposition_determinant.circuit_complexity_encoding.theory_with_continuous_lub
