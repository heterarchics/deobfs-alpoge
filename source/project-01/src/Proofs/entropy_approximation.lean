module

public import Proofs.tensor_refinement
public import Proofs.tensor_entropy_bound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.delta_kernel_encoding

variable {A B N N' M Q ι κ : Type} [Fintype A] [Fintype B] [Fintype N] [Fintype N'] [Fintype M] [Fintype Q]
  [Fintype ι] [Fintype κ]

def pair_to_triple (φ : B × N → A × N') (β : B × N) : A × N' × Unit := ((φ β).1, (φ β).2, ())

def one_point_to_sign_map (N' M : Type) [Fintype N'] [Fintype M] (q : Q → grid_pair) (δ : ℝ) : weighted_family (N' × Unit) :=
  (weighted_family.delta_family N').mul (constant_kernel_construction M q δ)

def is_quasi_polarizable_by (φ : B × N → A × N') (M : Type) [Fintype M] (q : Q → grid_pair) (δ : ℝ) (e' : weighted_family B) (e : weighted_family A) : Prop :=
  (push (e'.mul (weighted_family.delta_family N)) (pair_to_triple φ)).structure_dominance_transitive_closure (e.mul (one_point_to_sign_map N' M q δ))

omit [Fintype A] [Fintype B] [Fintype N] [Fintype N'] in
theorem push_preserves_injectivity {φ : B × N → A × N'} (hφ : Function.Injective φ) : Function.Injective (pair_to_triple φ) :=
  fun _ _ h => hφ (Prod.ext (congrArg (·.1) h) (congrArg (·.2.1) h))

omit [Fintype A] [Fintype B] in
theorem approximation_sufficient_condition {φ : B × N → A × N'} (hφ : Function.Injective φ) (c : B × N → M) (q : Q → grid_pair) {δ : ℝ}
    {e' : weighted_family B} {e : weighted_family A} {ψ' ψ} (coroot_commutes_with_other_e : delta_function_structure e' ψ') (he : delta_function_structure e ψ)
    (h_psi_injective : ∀ α α', (∀ l, e.d l = 0 → ψ α l = ψ α' l) → α = α')
    (almost_every : ∀ l, e'.d l = 0 ∨ (∃ p, q p = e'.d l) ∧ ∀ β β', c β = c β' →
      (∀ l', e.d l' = e'.d l → ψ (φ β).1 l' = ψ (φ β').1 l') → ψ' β.1 l = ψ' β'.1 l)
    (hw : e'.kronecker_delta_index ≤ e.kronecker_delta_index + δ) : is_quasi_polarizable_by φ M q δ e' e := by
  classical
  let χ : B × N → ∀ l, (e.mul (one_point_to_sign_map N' M q δ)).X l := fun β =>
    Sum.rec (ψ (φ β).1) (Sum.rec (fun _ => (φ β).2) fun _ => c β)
  have h_char_unique : ∀ β β', (∀ l, (e.mul (one_point_to_sign_map N' M q δ)).d l = 0 → χ β l = χ β' l) → β = β' := fun β β' h =>
    hφ (Prod.ext (h_psi_injective _ _ fun l hl => h (.inl l) hl) (h (.inr (.inl ())) rfl))
  refine push_dominates (push_preserves_injectivity hφ) (coroot_commutes_with_other_e.mul (delta_function_structure.delta_family N)) χ ?_ (fun β => ?_) (fun α x β h h₀ => ⟨β, ?_⟩)
    ?_ ?_ ?_
  · rintro (l | l | l) x
    exacts [he.wt l x, rfl, rfl]
  · have h₃ : (constant_kernel_construction M q δ).T () (fun _ => c β) = 1 := ite_eq_left fun _ _ => rfl
    exact (congrArg₂ (· * ·) (he.one _)
      ((congrArg₂ (· * ·) ((delta_function_structure.delta_family N').one (φ β).2) h₃).trans (mul_one 1))).trans (mul_one 1)
  · obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 h
    obtain ⟨h₂, h₃⟩ := mul_ne_zero_iff.1 h₂
    have h₁ := he.delta_function_unique_nonzero h₁
    have h₂ := (delta_function_structure.delta_family N').delta_function_unique_nonzero h₂
    have h₃ : ∀ u v, x (.inr (.inr u)) = x (.inr (.inr v)) := by_contra fun H => h₃ (ite_eq_right H)
    have hα : α.1 = (φ β).1 := h_psi_injective _ _ fun l hl => (congrFun h₁ l).symm.trans (h₀ (.inl l) hl)
    refine ⟨Prod.ext hα (Prod.ext ((congrFun h₂ ()).symm.trans (h₀ (.inr (.inl ())) rfl)) rfl), funext ?_⟩
    rintro (l | l | l)
    · exact (congrFun h₁ l).trans (by rw [hα])
    · exact h₀ _ rfl
    · exact (h₃ l none).trans (h₀ (.inr (.inr none)) rfl)
  · rintro (l | l)
    · exact (almost_every l).imp_right fun h => ⟨.inr (.inr (some _)), h.1.choose_spec⟩
    · exact .inl rfl
  · rintro (l | l) β β' h
    · rcases almost_every l with h₀ | ⟨⟨p, hp⟩, h₀⟩
      · rw [h_char_unique β β' fun l' hl' => h l' (hl'.trans h₀.symm)]
      · exact h₀ β β' (h (.inr (.inr (some p))) hp) fun l' hl' => h (.inl l') hl'
    · rw [h_char_unique β β' h]
  · change e'.kronecker_delta_index + 0 ≤ e.kronecker_delta_index + (0 + δ)
    rwa [add_zero, zero_add]

theorem trivial_entropy_is_zero (A : Type) [Fintype A] : (weighted_family.delta_family A).nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz = 0 := by simp [weighted_family.nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz, weighted_family.delta_family]

private theorem product_entropy_bound_delta_kernel_encoding {q : Q → grid_pair} {R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) (δ : ℝ) :
    (one_point_to_sign_map N' M q δ).nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz ≤ R := by
  rw [one_point_to_sign_map, weighted_family.mul_norm_eq_max, trivial_entropy_is_zero]
  exact max_le hR (Real.iSup_le (constant_kernel_d_norm_bound hR hq δ) hR)

theorem main_entropy_inequality_delta_kernel_encoding (F : Flat) [Nonempty A] [Nonempty B] [Nonempty N] [Nonempty N'] [Nonempty M]
    {φ : B × N → A × N'} (hφ : Function.Injective φ) {q : Q → grid_pair} {δ R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R)
    {b' : κ → weighted_family B} {a' : ι → weighted_family B} {b : κ → weighted_family A} {a : ι → weighted_family A} (hb : ∀ k, is_quasi_polarizable_by φ M q δ (b' k) (b k))
    (ha : ∀ i, is_quasi_polarizable_by φ M q δ (a' i) (a i)) (rb' : ∀ k, (b' k).nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz ≤ R) (ra' : ∀ i, (a' i).nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz ≤ R)
    (bool_flag_fin4 : ∀ k, (b k).nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz ≤ R) (addition_is_invariant : ∀ i, (a i).nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz ≤ R) (m : Matrix κ ι ℚ) :
    (onepoint_action 1 b' a' m).ex F 1 ≤ (onepoint_action 1 b a m).ex F 1 * Real.exp
      (Real.log (Fintype.card A * Fintype.card N') - Real.log (Fintype.card B * Fintype.card N) + 2 * δ +
        2 * Real.pi * R * Real.log (Fintype.card M) +
        7 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ))) := by
  have up := (tensor_product_exponent_bound F (s := 1) one_pos b' a' m (fun _ : Unit => weighted_family.delta_family N) (fun _ : Unit => weighted_family.delta_family N) 1
    hR rb' ra' (fun _ => (trivial_entropy_is_zero N).trans_le hR) fun _ => (trivial_entropy_is_zero N).trans_le hR).1
  have down := (tensor_product_exponent_bound F (s := 1) one_pos b a m (fun _ : Unit => one_point_to_sign_map N' M q δ)
    (fun _ : Unit => one_point_to_sign_map N' M q δ) 1 hR bool_flag_fin4 addition_is_invariant (fun _ => product_entropy_bound_delta_kernel_encoding hR hq δ) fun _ => product_entropy_bound_delta_kernel_encoding hR hq δ).2
  have mid := flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.ex_upper_bound_probabilistic_independence_bounds_2 F (entailment_congruence_indexed_norm_entropy_fiber_3 (s := 1) (fun k : κ × Unit => hb k.1) (fun i : ι × Unit => ha i.1)
    (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))) one_pos
  have cat : (computable_pair_computable_function_closure_5_2 1 (one_point_to_sign_map N' M q δ) (one_point_to_sign_map N' M q δ)).ex F 1 ≤
      Real.exp ((2 * δ + 2 * Real.pi * R * Real.log (Fintype.card M)) / 1) := by
    rw [one_point_to_sign_map, ex_multiplicative_in_product, ex_of_scaled_pair_eq_one F zero_le_one, one_mul]
    exact exponential_bound_constant_kernel_tensor F hR hq δ one_pos
  rw [unit_reduces_to, ex_of_scaled_pair_eq_one F zero_le_one, mul_one, ex_scaling_under_injective_embedding_delta_kernel_encoding_2 F (push_preserves_injectivity hφ)] at up
  rw [unit_reduces_to] at down
  refine up.trans ((mul_le_mul_of_nonneg_left (mid.trans (down.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left cat (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_2 _ _ _)) (Real.exp_pos _).le))) (Real.exp_pos _).le).trans_eq ?_)
  simp only [Fintype.card_prod, Fintype.card_unique, mul_one, one_mul, div_one, Nat.cast_mul, Real.exp_add]
  ring

def witt_congruence_pair (R : ℝ) (e' e : weighted_family A) : Prop := ∃ f, e'.bounded_refinement R f ∧ f.refinement_chain_implication e

theorem witt_congruence_pair.up {R : ℝ} {e' e : weighted_family A} (h : witt_congruence_pair R e' e) (c : ℝ) : witt_congruence_pair R (e'.up c) (e.up c) :=
  let ⟨_, h₁, h₂⟩ := h
  ⟨_, h₁.up c, h₂.up c⟩

theorem witt_congruence_pair.mul {R : ℝ} {e' e : weighted_family A} {f' f : weighted_family B} (h : witt_congruence_pair R e' e) (h' : witt_congruence_pair R f' f) :
    witt_congruence_pair R (e'.mul f') (e.mul f) :=
  let ⟨_, h₁, h₂⟩ := h
  let ⟨_, h₁', h₂'⟩ := h'
  ⟨_, h₁.mul h₁', h₂.mul h₂'⟩

def bounded_approximation_condition_delta_kernel_encoding (φ : B × N → A × N') (M : Type) [Fintype M] (q : Q → grid_pair) (δ R : ℝ) (e' : weighted_family B) (e : weighted_family A) : Prop :=
  ∃ f' f, e'.structure_dominance_transitive_closure f' ∧ is_quasi_polarizable_by φ M q δ f' f ∧ witt_congruence_pair R f e ∧ f'.nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz ≤ R ∧ f.nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz ≤ R

theorem bounded_approximation_inequality (F : Flat) [Nonempty A] [Nonempty B] [Nonempty N] [Nonempty N'] [Nonempty M]
    {φ : B × N → A × N'} (hφ : Function.Injective φ) {q : Q → grid_pair} {δ R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R)
    {b' : κ → weighted_family B} {a' : ι → weighted_family B} {b : κ → weighted_family A} {a : ι → weighted_family A} (hb : ∀ k, bounded_approximation_condition_delta_kernel_encoding φ M q δ R (b' k) (b k))
    (ha : ∀ i, bounded_approximation_condition_delta_kernel_encoding φ M q δ R (a' i) (a i)) (m : Matrix κ ι ℚ) {D μ : ℝ}
    (hD : Real.log (Fintype.card A * Fintype.card N') - Real.log (Fintype.card B * Fintype.card N) ≤ D)
    (hμ : Real.log (Fintype.card M) ≤ μ) :
    (onepoint_action 1 b' a' m).ex F 1 ≤ Real.exp (D + 2 * δ + 2 * Real.pi * R * μ +
      14 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ))) * (onepoint_action 1 b a m).ex F 1 := by
  choose b₁ b₂ hb₁ hb₂ hd3 h_choose_witness choose_b_property using hb
  choose a₁ a₂ ha₁ ha₂ ha₃ h_choose_3 aux_choose_result using ha
  choose b₃ hd3 h_7 using hd3
  choose a₃ ha₃ h_a4_zero using ha₃
  have h₁ := flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.ex_upper_bound_probabilistic_independence_bounds_2 F (entailment_congruence_indexed_norm_entropy_fiber_3 (s := 1) hb₁ ha₁ m) one_pos
  have h₂ := main_entropy_inequality_delta_kernel_encoding F hφ hR hq hb₂ ha₂ h_choose_witness h_choose_3 choose_b_property aux_choose_result m
  have h₃ := matrix_entropy_approximate_bound F (s := 1) one_pos hR hd3 ha₃ m
  have h₄ := matrix_entropy_monotone_indexed_norm_entropy_fiber_2 F (s := 1) one_pos h_7 h_a4_zero m
  refine h₁.trans (h₂.trans ((mul_le_mul_of_nonneg_right (h₃.trans (mul_le_mul_of_nonneg_right h₄
    (Real.exp_pos _).le)) (Real.exp_pos _).le).trans ?_))
  rw [mul_assoc, mul_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_2 _ _ _)
  have := mul_le_mul_of_nonneg_left hμ (by positivity : 0 ≤ 2 * Real.pi * R)
  linarith

omit [Fintype A] [Fintype B] in
theorem injective_embedding_from_surjective_cover {m lo : ℕ} (τ : Fin m → A → B) (S : B → Finset (Fin m))
    (hS : ∀ x c, c ∈ S x ↔ ∃ ω, τ c ω = x) (h : ∀ x, lo ≤ #(S x)) :
    ∃ φ : B × Fin lo → A × Fin m, Function.Injective φ ∧ ∀ β, τ (φ β).2 (φ β).1 = β.1 := by
  choose f hf using fun x => Function.Embedding.exists_of_card_le_finset ((Fintype.card_fin lo).trans_le (h x))
  choose ω hω using fun (β : B × Fin lo) => (hS _ _).1 (mem_coe.1 (hf β.1 ⟨β.2, rfl⟩))
  refine ⟨fun β => (ω β, f β.1 β.2), ?_, hω⟩
  rintro ⟨x, r⟩ ⟨x', r'⟩ H
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj H
  obtain rfl : x = x' := (hω (x, r)).symm.trans (by rw [h₁, h₂]; exact hω (x', r'))
  exact Prod.ext rfl ((f x).injective h₂)

omit [Fintype A] [Fintype B] in
theorem injective_embedding_from_bounded_fiber {m hi : ℕ} (τ : Fin m → A → B) (hτ : ∀ c, Function.Injective (τ c))
    (S : B → Finset (Fin m)) (hS : ∀ x c, c ∈ S x ↔ ∃ ω, τ c ω = x) (h : ∀ x, #(S x) ≤ hi) :
    ∃ φ : A × Fin m → B × Fin hi, Function.Injective φ ∧ ∀ β, (φ β).1 = τ β.2 β.1 := by
  have f : ∀ x, S x ↪ Fin hi := fun x =>
    (Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe, Fintype.card_fin] using h x)).some
  have key : ∀ x x' c c', x = x' → f x c = f x' c' → c.1 = c'.1 := by
    rintro x _ c c' rfl H
    rw [(f x).injective H]
  refine ⟨fun β => (τ β.2 β.1, f _ ⟨β.2, (hS _ _).2 ⟨β.1, rfl⟩⟩), ?_, fun _ => rfl⟩
  rintro ⟨ω, c⟩ ⟨ω', c'⟩ H
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj H
  obtain rfl : c = c' := key _ _ _ _ h₁ h₂
  exact Prod.ext (hτ c h₁) rfl

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.delta_kernel_encoding
