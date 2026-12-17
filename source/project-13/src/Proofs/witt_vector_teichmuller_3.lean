import Proofs.witt_vector_frobenius_7

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

variable {p : ℕ} [Fact p.Prime]

private theorem unitriangular_diagonal_coeff_nonzero {A σ : Type} [Fintype σ] [DecidableEq σ]
    (w : Matrix σ A (witt_vector_over_Zp p)) (f : σ → A)
    (α₀ : σ) (hd : ∀ α, (w α (f α)).coeff 0 ≠ 0)
    (ho : ∀ α, α ≠ α₀ → ∀ β, β ≠ α → (w α (f β)).coeff 0 = 0) : matrix_submodule_retraction w := by
  unfold matrix_submodule_retraction
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have ev : ∀ β, ∑ α, g α * (w α (f β)).coeff 0 = 0 := fun β => by
    simpa [Finset.sum_apply] using congrFun hg (f β)
  have h0 : g α₀ = 0 := by
    have := ev α₀
    rw [Finset.sum_eq_single α₀ (fun α _ hα => by rw [ho α hα α₀ (Ne.symm hα), mul_zero])
        (by simp)] at this
    exact (mul_eq_zero.1 this).resolve_right (hd α₀)
  intro β
  by_cases hβ : β = α₀
  · exact hβ ▸ h0
  have := ev β
  rw [Finset.sum_eq_single β (fun α _ hα => by
      by_cases h : α = α₀
      · rw [h, h0, zero_mul]
      · rw [ho α h β (Ne.symm hα), mul_zero]) (by simp)] at this
  exact (mul_eq_zero.1 this).resolve_right (hd β)

private theorem coeff_zero_nonzero_implies {A : Type} (v : A → witt_vector_over_Zp p) (a : A) (ha : (v a).coeff 0 ≠ 0) :
    matrix_submodule_retraction (Matrix.of fun (_ : Unit) => v) :=
  unitriangular_diagonal_coeff_nonzero _ (fun _ => a) () (fun _ => ha) (fun _ h => absurd rfl h)

private theorem p_divides_zero_coeff_witt_vector (x : witt_vector_over_Zp p) (h : x.coeff 0 = 0) : (p : witt_vector_over_Zp p) ∣ x := by
  by_cases hx : x = 0
  · exact hx ▸ dvd_zero _
  obtain ⟨k, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul x hx
  cases k with
  | zero => simp at h; exact absurd h hb
  | succ k => exact ⟨(p : witt_vector_over_Zp p) ^ k * b, by ring⟩

private theorem exp_tower_bound (n : ℕ) (x : witt_vector_over_Zp p) : ∃ t : ℕ → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p,
    (p : witt_vector_over_Zp p) ^ n ∣ x - ∑ c ∈ Finset.range n,
        (p : witt_vector_over_Zp p) ^ c * WittVector.teichmuller p (t c) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨t, y, hy⟩ := ih
    obtain ⟨z, hz⟩ := p_divides_zero_coeff_witt_vector (y - WittVector.teichmuller p (y.coeff 0)) (by
      have := (WittVector.constantCoeff (p := p) (R := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).map_sub y
          (WittVector.teichmuller p (y.coeff 0))
      simp only [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero,
          sub_self] at this
      exact this)
    refine ⟨fun c => if c < n then t c else y.coeff 0, z, ?_⟩
    have e : ∑ c ∈ Finset.range n, (p : witt_vector_over_Zp p) ^ c * WittVector.teichmuller p
        (if c < n then t c else y.coeff 0) =
        ∑ c ∈ Finset.range n, (p : witt_vector_over_Zp p) ^ c * WittVector.teichmuller p (t c) :=
      Finset.sum_congr rfl fun c hc => by rw [ite_eq_left (Finset.mem_range.1 hc)]
    simp only [Finset.sum_range_succ, e, lt_irrefl, ite_false]
    calc x - (∑ c ∈ Finset.range n, (p : witt_vector_over_Zp p) ^ c * WittVector.teichmuller p (t c) +
          (p : witt_vector_over_Zp p) ^ n * WittVector.teichmuller p (y.coeff 0))
        = (p : witt_vector_over_Zp p) ^ n * (y - WittVector.teichmuller p (y.coeff 0)) := by
          rw [← sub_sub, hy]; ring
      _ = (p : witt_vector_over_Zp p) ^ (n + 1) * z := by rw [hz]; ring

section sigma_type_of_fin_pairs
variable {A J : Type} [DecidableEq A] [Fintype J] [DecidableEq J] {N : ℕ}

private def indicator_plus_adjacency_sum (a : A) (k : J → A) (s : J → witt_vector_over_Zp p) (l : A) : witt_vector_over_Zp p :=
  (if l = a then 1 else 0) + ∑ j, if k j = l then s j else 0

private def pair_indicator_matrix_entry (k : J → A) (s : J → witt_vector_over_Zp p) (b : Fin N × J) : A ⊕ (Fin N × J) → witt_vector_over_Zp p :=
  Sum.elim (fun l => if k b.2 = l then s b.2 else 0) fun b' => if b' = b then 1 else 0

private def base_matrix_construction (a : A) (k : J → A) (s : J → witt_vector_over_Zp p) :
    Matrix (Option (Fin N × J)) (A ⊕ (Fin N × J)) (witt_vector_over_Zp p) :=
  Matrix.of fun α => α.elim (Sum.elim (indicator_plus_adjacency_sum a k s) 0) (pair_indicator_matrix_entry k s)

private def auxiliary_matrix_construction (a : A) (k : J → A) (s : J → witt_vector_over_Zp p) (i : Fin N) (t : Finset J) :
    Matrix (Option J) (A ⊕ (Fin N × J)) (witt_vector_over_Zp p) :=
  Matrix.of fun α => α.elim (Sum.elim (indicator_plus_adjacency_sum a k s) 0 - ∑ j ∈ t, pair_indicator_matrix_entry k s (i, j)) fun j =>
      pair_indicator_matrix_entry k s (i, j)

private def integer_sign_vector (a : A) (i : Fin N) : A ⊕ (Fin N × J) → ℤ :=
  Sum.elim (fun l => if l = a then 1 else 0) fun b => if b.1 = i then -1 else 0

variable {a : A} {k : J → A} {s : J → witt_vector_over_Zp p}

omit [Fintype J] in
private theorem pair_entry_coeff_zero (hka : ∀ j, k j = a → s j = 0) (b : Fin N × J) :
    (pair_indicator_matrix_entry k s b (.inl a)).coeff 0 = 0 := by
  by_cases h : k b.2 = a
  · simp [pair_indicator_matrix_entry, h, hka _ h]
  · simp [pair_indicator_matrix_entry, h]

omit [DecidableEq J] in
private theorem indicator_at_a_equals_one (hka : ∀ j, k j = a → s j = 0) : indicator_plus_adjacency_sum a k s a = 1 := by
  simp only [indicator_plus_adjacency_sum, ite_true]
  rw [Finset.sum_eq_zero fun j _ => by by_cases h : k j = a <;> simp [h, hka], add_zero]

private theorem block_matrix_unimodularity (hka : ∀ j, k j = a → s j = 0) :
    matrix_submodule_retraction (base_matrix_construction (N := N) a k s) := by
  refine unitriangular_diagonal_coeff_nonzero _ (fun α => α.elim (.inl a) .inr) none
      (fun α => ?_) fun α hα β hβ => ?_
  · cases α with
    | none => simp [base_matrix_construction, indicator_at_a_equals_one hka]
    | some b => simp [base_matrix_construction, pair_indicator_matrix_entry]
  · cases α with
    | none => exact absurd rfl hα
    | some b =>
      cases β with
      | none => simpa [base_matrix_construction] using pair_entry_coeff_zero hka b
      | some b' =>
        have hb : b' ≠ b := fun h => hβ (congrArg some h)
        simp [base_matrix_construction, pair_indicator_matrix_entry, hb]

private theorem modified_matrix_has_property (hka : ∀ j, k j = a → s j = 0) (i : Fin N) (t : Finset J) :
    matrix_submodule_retraction (auxiliary_matrix_construction a k s i t) := by
  refine unitriangular_diagonal_coeff_nonzero _ (fun α => α.elim (.inl a) fun j => .inr (i, j)) none (fun α => ?_)
    fun α hα β hβ => ?_
  · cases α with
    | none =>
      have : ∑ j ∈ t, pair_indicator_matrix_entry k s (i, j) (.inl a) = 0 := Finset.sum_eq_zero fun j _ => by
        by_cases h : k j = a
        · simp [pair_indicator_matrix_entry, h, hka _ h]
        · simp [pair_indicator_matrix_entry, h]
      simp [auxiliary_matrix_construction, indicator_at_a_equals_one hka, Finset.sum_apply, this]
    | some j => simp [auxiliary_matrix_construction, pair_indicator_matrix_entry]
  · cases α with
    | none => exact absurd rfl hα
    | some j =>
      cases β with
      | none => simpa [auxiliary_matrix_construction] using pair_entry_coeff_zero hka (i, j)
      | some j' =>
        have hj : j' ≠ j := fun h => hβ (congrArg some h)
        simp [auxiliary_matrix_construction, pair_indicator_matrix_entry, hj]

private theorem row_update_inserts_index (i : Fin N) {t : Finset J} {j : J} (hj : j ∉ t) :
    (auxiliary_matrix_construction a k s i t).updateRow none
        (auxiliary_matrix_construction a k s i t none + ((p : witt_vector_over_Zp p) ^ 0 * -1) • auxiliary_matrix_construction a k s i t (some j)) =
      auxiliary_matrix_construction a k s i (insert j t) := by
  refine Matrix.ext fun α β => ?_
  cases α with
  | none =>
    simp only [Matrix.updateRow_self, auxiliary_matrix_construction, Matrix.of_apply, Option.elim, Finset.sum_insert hj,
        Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, pow_zero, one_mul, smul_eq_mul]
    ring
  | some j' => simp [auxiliary_matrix_construction, Matrix.updateRow_ne]

private theorem full_set_row_evaluation (i : Fin N) :
    auxiliary_matrix_construction a k s i Finset.univ none = fun β => ((integer_sign_vector (J := J) a i β : ℤ) : witt_vector_over_Zp p) := by
  funext β
  cases β with
  | inl l =>
    simp only [auxiliary_matrix_construction, Matrix.of_apply, Option.elim, Pi.sub_apply, Sum.elim_inl,
        Finset.sum_apply, pair_indicator_matrix_entry,
      indicator_plus_adjacency_sum, integer_sign_vector]
    split_ifs <;> simp
  | inr b =>
    simp only [auxiliary_matrix_construction, Matrix.of_apply, Option.elim, Pi.sub_apply, Sum.elim_inr,
        Finset.sum_apply, pair_indicator_matrix_entry,
      integer_sign_vector, Pi.zero_apply, zero_sub]
    by_cases h : b.1 = i
    · rw [ite_eq_left h, Finset.sum_eq_single b.2
          (fun j _ hj => ite_eq_right fun e => hj (by rw [e])) (by simp)]
      simp [Prod.ext_iff, h]
    · rw [ite_eq_right h, Finset.sum_eq_zero fun j _ => ite_eq_right fun e => h (by rw [e])]
      simp
end sigma_type_of_fin_pairs

section Rule
variable [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : greedy_basis_inductive W n} {ρ : morphism_family_type W n} {κ : ℝ}

private def select_component_at_index {σ : Type} (j₀ : Fin n) (e : σ → ℝ≥0) : σ × Fin n → ℝ≥0 :=
  fun q => if q.2 = j₀ then e q.1 else 0

private theorem select_distributes_over_sum {σ ι : Type} (j₀ : Fin n) (e : ι → σ → ℝ≥0) (t : Finset ι) :
    select_component_at_index j₀ (∑ i ∈ t, e i) = ∑ i ∈ t, select_component_at_index j₀ (e i) := by
  funext q
  simp only [select_component_at_index, Finset.sum_apply]
  split_ifs <;> simp

private theorem select_commutes_with_scalar {σ : Type} (j₀ : Fin n) (c : ℝ≥0) (e : σ → ℝ≥0) :
    select_component_at_index j₀ (c • e) = c • select_component_at_index j₀ e := by
  funext q
  simp only [select_component_at_index, Pi.smul_apply]
  split_ifs <;> simp

private theorem select_decomposes_constant_one {σ : Type} [Fintype σ] [DecidableEq σ] (j₀ : Fin n) :
    select_component_at_index j₀ (fun _ : σ => (1 : ℝ≥0)) = ∑ α, select_component_at_index j₀ (Pi.single α 1) := by
  rw [← select_distributes_over_sum]
  congr 1
  funext β
  simp [Finset.sum_apply, Pi.single_apply]

private theorem bilinear_form_identity_algebraic_number_theory_minkowski {σ : Type} [Fintype σ] [DecidableEq σ] (j₀ : Fin n)
    (e e' : σ → ℝ≥0) :
    ∑ x, ∑ y, (select_component_at_index j₀ e x : ℝ) * measure_minkowski_constructions.inner_product_of_up_maps_formula σ n κ x y * (select_component_at_index j₀ e' y : ℝ) =
      ((j₀ : ℕ) + 1) * κ * ∑ α, (e α : ℝ) * e' α := by
  simp only [select_component_at_index, measure_minkowski_constructions.inner_product_of_up_maps_formula, Fintype.sum_prod_type]
  simp [apply_ite, ite_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => by ring

private theorem rho_vanishes_at_zero (hρ : good_morphism_structure ζ ρ κ) {A σ : Type} [Fintype A] [DecidableEq A]
    [Fintype σ]
    (E : A → product_finite_type → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p)) (hE : uniform_random_variable fun ω α => E α ω)
    (hw : matrix_submodule_retraction w) :
    ρ E w 0 = 0 := by
  simpa [normed_smul_metric_space.zero_smul'] using hρ.smul E w 0 0 hE hw

omit [NeZero p] in
private theorem free_mf_sum_preservation {X X' ι : Type} (Φ : (X → ℝ≥0) → W.M.F) (Φ' : (X' → ℝ≥0) → W.M.F)
    (add : ∀ a b, Φ (a + b) = Φ a ⊞₂ Φ b) (add' : ∀ a b, Φ' (a + b) = Φ' a ⊞₂ Φ' b)
    (zero : Φ 0 = Φ' 0)
    (c : ι → X → ℝ≥0) (c' : ι → X' → ℝ≥0) (hc : ∀ i, Φ (c i) = Φ' (c' i)) (t : Finset ι) :
    Φ (∑ i ∈ t, c i) = Φ' (∑ i ∈ t, c' i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add, add', hc, ih]

private theorem rho_single_index_reduction (hρ : good_morphism_structure ζ ρ κ) {A σ : Type} [Fintype A] [DecidableEq A]
    [Fintype σ] [DecidableEq σ]
    (E : A → product_finite_type → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p)) (hE : uniform_random_variable fun ω α => E α ω)
    (hw : matrix_submodule_retraction w) (α : σ)
    (j₀ : Fin n) :
    ρ E w (select_component_at_index j₀ (Pi.single α 1)) =
        ρ E (Matrix.of fun _ : Unit => w α) (Pi.single ((), j₀) 1) := by
  let i : Unit ↪ σ := ⟨fun _ => α, fun _ _ _ => rfl⟩
  have hi : ∀ u, i u = α := fun _ => rfl
  rw [hρ.sub E w i _ hE hw fun q hq => ?_]
  · congr 1
    funext q
    simp [select_component_at_index, Pi.single_apply, Prod.ext_iff, hi]
  · have : q.1 ≠ α := fun h => hq ⟨(), h.symm⟩
    simp [select_component_at_index, this]

private theorem rho_isometry (hρ : good_morphism_structure ζ ρ κ) {A σ : Type} [Fintype A] [DecidableEq A]
    [Fintype σ]
    [DecidableEq σ] (E : A → product_finite_type → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p))
        (hE : uniform_random_variable fun ω α => E α ω)
    (hw : matrix_submodule_retraction w) (j₀ : Fin n) (e e' : σ → ℝ≥0) :
    dist (ρ E w (select_component_at_index j₀ e)) (ρ E w (select_component_at_index j₀ e')) ^ 2 =
      ((j₀ : ℕ) + 1) * κ * ∑ α, ((e α : ℝ) - e' α) ^ 2 := by
  rw [polarization_identity_measure_minkowski_constructions, hρ.gram E w _ _ hE hw, hρ.gram E w _ _ hE hw, hρ.gram E w _ _ hE hw,
      bilinear_form_identity_algebraic_number_theory_minkowski,
    bilinear_form_identity_algebraic_number_theory_minkowski, bilinear_form_identity_algebraic_number_theory_minkowski]
  have e : ∑ α, ((e α : ℝ) - e' α) ^ 2 = ∑ α, (e α : ℝ) * e α + ∑ α, (e' α : ℝ) * e' α -
      2 * ∑ α, (e α : ℝ) * e' α := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  ring

private theorem rho_inclusion_compatibility (hρ : good_morphism_structure ζ ρ κ) {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B]
    [DecidableEq B] (Z : A → product_finite_type → ZMod (p ^ n)) (E : A ⊕ B → product_finite_type → ZMod (p ^ n))
        (h_indep_5 : ∀ l, E (.inl l) = Z l)
    (morphism_evaluation_at_points : uniform_random_variable fun ω α => Z α ω) (hE : uniform_random_variable fun ω α => E α ω) (v : A → witt_vector_over_Zp p)
    (boolean_component_weight : matrix_submodule_retraction (Matrix.of fun _ : Unit => v)) (q : Unit × Fin n → ℝ≥0) :
    ρ Z (Matrix.of fun _ : Unit => v) q = ρ E (Matrix.of fun _ : Unit => Sum.elim v 0) q := by
  let L : Matrix A (A ⊕ B) ℤ := Matrix.of fun α β => if β = .inl α then 1 else 0
  have flat_case_split : ∀ α ω, ∑ β, (L α β : ZMod (p ^ n)) * E β ω = Z α ω := fun α ω => by
    simp [L, h_indep_5]
  have hZ' : uniform_random_variable fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * E β ω := by simpa only [flat_case_split] using morphism_evaluation_at_points
  have h := hρ.pull E L (Matrix.of fun _ : Unit => v) q hE hZ' boolean_component_weight
  simp only [flat_case_split] at h
  rw [h]
  congr 1
  funext u β
  cases β with
  | inl l => simp [L, Matrix.mul_apply]
  | inr b => simp [L, Matrix.mul_apply]

private theorem rho_linear_combination_evaluation (hρ : good_morphism_structure ζ ρ κ) {A : Type} [Fintype A] [DecidableEq A]
    (E : A → product_finite_type → ZMod (p ^ n)) (hE : uniform_random_variable fun ω α => E α ω) (L : A → ℤ) (a : A) (ha : L a = 1)
    (q : Unit × Fin n → ℝ≥0) :
    (uniform_random_variable fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * E β ω) ∧
      ρ E (Matrix.of fun _ : Unit => fun β => ((L β : ℤ) : witt_vector_over_Zp p)) q =
        ζ (fun _ : Unit => fun ω => ∑ β, (L β : ZMod (p ^ n)) * E β ω) q := by
  let f : (A → ZMod (p ^ n)) →+ (Unit → ZMod (p ^ n)) :=
    AddMonoidHom.mk' (fun v _ => ∑ β, (L β : ZMod (p ^ n)) * v β) fun v v' => by
      funext _
      simp [mul_add, Finset.sum_add_distrib]
  have hu : uniform_random_variable fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * E β ω :=
    hE.comp (probabilistic_independence_bounds.surj_hom_preserves_independence f fun c => ⟨Pi.single a (c ()), funext fun _ => by
      simp [f, Pi.single_apply, ha]⟩)
  refine ⟨hu, ?_⟩
  have one : matrix_submodule_retraction (1 : Matrix Unit Unit (witt_vector_over_Zp p)) :=
    unitriangular_diagonal_coeff_nonzero _ id () (fun _ => by simp) fun _ h => absurd rfl h
  have h := hρ.pull E (Matrix.of fun (_ : Unit) β => L β)
      (1 : Matrix Unit Unit (witt_vector_over_Zp p)) q hE hu one
  simp only [Matrix.one_mul, Matrix.of_apply] at h
  rw [← hρ.base _ q hu, h]
  rfl
end Rule

section valuation_zero_splitting
variable [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : greedy_basis_inductive W n} {ρ : morphism_family_type W n} {κ : ℝ}
  {A J : Type} [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J] {N : ℕ} {a : A} {k : J → A}
  {s : J → witt_vector_over_Zp p}

private def extend_weight_by_index (i : Fin N) : Option (Fin N × J) → ℝ≥0 :=
  fun α => α.elim 1 fun b => if b.1 = i then 1 else 0

private def uniform_option_vector (N : ℕ) : Option (Fin N × J) → ℝ≥0 := fun α => α.elim 1 fun _ => (N : ℝ≥0)⁻¹

private theorem rho_invariant_under_finite_subset (hρ : good_morphism_structure ζ ρ κ) (E : A ⊕ (Fin N × J) → product_finite_type → ZMod (p ^ n))
    (hE : uniform_random_variable fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) (i : Fin N)
    (t : Finset J) :
    ρ E (auxiliary_matrix_construction a k s i t) (select_component_at_index j₀ fun _ => 1) =
        ρ E (auxiliary_matrix_construction a k s i ∅) (select_component_at_index j₀ fun _ => 1) := by
  induction t using Finset.induction_on with
  | empty => rfl
  | insert j t hj ih =>
    rw [← ih, ← row_update_inserts_index i hj]
    exact hρ.shear_map E _ _ none (some j) 0 (-1) (by simp) hE
        (modified_matrix_has_property hka i t) fun _ => le_rfl

private theorem rho_indicator_equals_full_matrix (hρ : good_morphism_structure ζ ρ κ) (E : A ⊕ (Fin N × J) → product_finite_type → ZMod (p ^ n))
    (hE : uniform_random_variable fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) (i : Fin N) :
    ρ E (base_matrix_construction a k s) (select_component_at_index j₀ (extend_weight_by_index i)) =
      ρ E (auxiliary_matrix_construction a k s i Finset.univ) (select_component_at_index j₀ fun _ => 1) := by
  rw [rho_invariant_under_finite_subset hρ E hE hka j₀ i]
  let e : Option J ↪ Option (Fin N × J) :=
    ⟨Option.map fun j => (i, j), Option.map_injective fun _ _ h => (Prod.ext_iff.1 h).2⟩
  have he : ∀ α, e α = Option.map (fun j => (i, j)) α := fun _ => rfl
  rw [hρ.sub E _ e _ hE (block_matrix_unimodularity hka) fun q hq => ?_]
  · congr 1
    · funext α β
      cases α <;> simp [he, base_matrix_construction, auxiliary_matrix_construction]
    · funext q
      rcases q with ⟨α, j⟩
      cases α <;> simp [he, select_component_at_index, extend_weight_by_index]
  · rcases q with ⟨α, j⟩
    cases α with
    | none => exact absurd ⟨none, rfl⟩ hq
    | some b =>
      have : b.1 ≠ i := fun h => hq ⟨some b.2, by simp [he, ← h]⟩
      simp [select_component_at_index, extend_weight_by_index, this]

private theorem mass_smul (hρ : good_morphism_structure ζ ρ κ) (E : A ⊕ (Fin (N + 1) × J) → product_finite_type → ZMod (p ^ n))
    (hE : uniform_random_variable fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) :
    ρ E (base_matrix_construction a k s) (select_component_at_index j₀ (uniform_option_vector (N + 1))) =
      ((N : ℝ≥0) + 1)⁻¹ • ρ E (base_matrix_construction a k s) (∑ i, select_component_at_index j₀ (extend_weight_by_index i)) := by
  rw [← hρ.smul _ _ _ _ hE (block_matrix_unimodularity hka), ← select_distributes_over_sum, ← select_commutes_with_scalar]
  congr 2
  funext α
  cases α with
  | none =>
    simp only [uniform_option_vector, extend_weight_by_index, Option.elim, Pi.smul_apply, Finset.sum_apply,
        Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, nsmul_eq_mul, mul_one]
    push_cast
    rw [inv_mul_cancel₀ (by positivity)]
  | some b =>
    simp [uniform_option_vector, extend_weight_by_index, Finset.sum_apply]

private theorem dist_squared_bound_algebraic_number_theory_minkowski (hρ : good_morphism_structure ζ ρ κ) (Z : A → product_finite_type → ZMod (p ^ n))
    (E : A ⊕ (Fin (N + 1) × J) → product_finite_type → ZMod (p ^ n)) (h_indep_5 : ∀ l, E (.inl l) = Z l)
    (morphism_evaluation_at_points : uniform_random_variable fun ω α => Z α ω)
    (hE : uniform_random_variable fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) :
    dist (ρ Z (Matrix.of fun _ : Unit => indicator_plus_adjacency_sum a k s) (Pi.single ((), j₀) 1))
        (ρ E (base_matrix_construction a k s) (select_component_at_index j₀ (uniform_option_vector (N + 1)))) ^ 2 =
      ((j₀ : ℕ) + 1) * κ * (Fintype.card J / (N + 1)) := by
  have boolean_component_weight : matrix_submodule_retraction (Matrix.of fun _ : Unit => indicator_plus_adjacency_sum a k s) :=
      coeff_zero_nonzero_implies _ a (by simp [indicator_at_a_equals_one hka])
  rw [rho_inclusion_compatibility hρ Z E h_indep_5 morphism_evaluation_at_points hE _ boolean_component_weight,
    show (Matrix.of fun _ : Unit => Sum.elim (indicator_plus_adjacency_sum a k s) (0 : Fin (N + 1) × J → witt_vector_over_Zp p)) =
      Matrix.of fun _ : Unit => base_matrix_construction a k s none from rfl,
    ← rho_single_index_reduction hρ E _ hE (block_matrix_unimodularity hka) none j₀,
        rho_isometry hρ E _ hE (block_matrix_unimodularity hka)]
  congr 1
  rw [Fintype.sum_option]
  simp [uniform_option_vector]
  field_simp
end valuation_zero_splitting

theorem trivial_section_implies_trivial_main_result : trivial_section_implies_trivial := by
  intro p _ _ W _ D S U lam m hU hI ok h_extra_12 o ho ξ index_map_x hξ neg_varpi_le_xi A _ _ Z w morphism_evaluation_at_points hw _
  have hZ' : uniform_random_variable fun ω α => probabilistic_independence_bounds.subgroup_map p (o + 1) (Z α ω) := teichmuller_lift_preserves_independence morphism_evaluation_at_points fun _ => by omega
  obtain ⟨a, ha⟩ : ∃ a, (w () a).coeff 0 ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact (show LinearIndependent _ _ from hw).ne_zero () (funext h)
  obtain ⟨u, hu⟩ := WittVector.isUnit_of_coeff_zero_ne_zero _ ha
  let w₀ : A → witt_vector_over_Zp p := fun l => ((u⁻¹ : (witt_vector_over_Zp p)ˣ) : witt_vector_over_Zp p) * w () l
  have hw₀ : w₀ a = 1 := by simp [w₀, ← hu]
  have h_base_change_fiber : matrix_submodule_retraction (Matrix.of fun (α : Unit) l => ((u⁻¹ : (witt_vector_over_Zp p)ˣ) : witt_vector_over_Zp p) * w α l) :=
    coeff_zero_nonzero_implies w₀ a (by rw [hw₀]; simp)
  choose t ht using fun l => exp_tower_bound (m + 1) (w₀ l)
  let t' : A → ℕ → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p := fun l c => if l = a then 0 else t l c
  let k : A × Fin (m + 1) → A := Prod.fst
  let s : A × Fin (m + 1) → witt_vector_over_Zp p := fun j =>
      (p : witt_vector_over_Zp p) ^ (j.2 : ℕ) * WittVector.teichmuller p (t' j.1 j.2)
  have hka : ∀ j, k j = a → s j = 0 := fun j h => by simp [k, s, t', h]
  have poly_congruent_mod_uniformizer_implies_divisibility : ∀ l, (p : witt_vector_over_Zp p) ^ (m + 1) ∣ w₀ l - indicator_plus_adjacency_sum a k s l := fun l => by
    by_cases hl : l = a
    · rw [hl, hw₀, indicator_at_a_equals_one hka, sub_self]
      exact dvd_zero _
    · have e : indicator_plus_adjacency_sum a k s l = ∑ c ∈ Finset.range (m + 1),
          (p : witt_vector_over_Zp p) ^ c * WittVector.teichmuller p (t l c) := by
        rw [← Fin.sum_univ_eq_sum_range (fun c =>
            (p : witt_vector_over_Zp p) ^ c * WittVector.teichmuller p (t l c))]
        simp [indicator_plus_adjacency_sum, hl, k, s, t', Fintype.sum_prod_type]
      rw [e]
      exact ht l
  have lift_congruence : ξ Z w (Pi.single ((), ⟨o, ho⟩) 1) =
      ξ Z (Matrix.of fun _ : Unit => indicator_plus_adjacency_sum a k s) (Pi.single ((), ⟨o, ho⟩) 1) := by
    exact (hξ.2.unit Z w _ (fun _ => ((u⁻¹ : (witt_vector_over_Zp p)ˣ) : witt_vector_over_Zp p)) morphism_evaluation_at_points hw fun _ =>
        Units.isUnit _).symm.trans
      (hξ.1.1.congr Z _ _ _ morphism_evaluation_at_points h_base_change_fiber fun _ l => poly_congruent_mod_uniformizer_implies_divisibility l)
  have val_eq_mod : index_map_x (fun α ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
      index_map_x (fun α ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (Z α ω)) (Matrix.of fun _ : Unit => indicator_plus_adjacency_sum a k s)
        (Pi.single ((), Fin.last o) 1) := by
    exact (neg_varpi_le_xi.2.unit _ w _ (fun _ => ((u⁻¹ : (witt_vector_over_Zp p)ˣ) : witt_vector_over_Zp p)) hZ' hw fun _ =>
        Units.isUnit _).symm.trans
      (neg_varpi_le_xi.1.1.congr _ _ _ _ hZ' h_base_change_fiber fun _ l => (pow_dvd_pow _ (by omega)).trans (poly_congruent_mod_uniformizer_implies_divisibility l))
  rw [lift_congruence, val_eq_mod]

  have key : ∀ N : ℕ, dist (index_map_x (fun α ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (Z α ω))
      (Matrix.of fun _ : Unit => indicator_plus_adjacency_sum a k s)
      (Pi.single ((), Fin.last o) 1)) (ξ Z (Matrix.of fun _ : Unit => indicator_plus_adjacency_sum a k s)
          (Pi.single ((), ⟨o, ho⟩) 1)) ^ 2 ≤
      4 * (((o : ℝ) + 1) * inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U) * (Fintype.card (A × Fin (m + 1)) / (N + 1))) :=
          fun N => by
    obtain ⟨V, hY, -, -⟩ := hξ.1.1.exists_independent_single_family (B := Fin (N + 1) × (A × Fin (m + 1))) Z Z morphism_evaluation_at_points morphism_evaluation_at_points
    have hY' : uniform_random_variable fun ω α => probabilistic_independence_bounds.subgroup_map p (o + 1) (Sum.elim Z V α ω) :=
        teichmuller_lift_preserves_independence hY fun _ => by omega
    have lam_ge_100 := block_matrix_unimodularity (N := N + 1) hka
    have d₁ := dist_squared_bound_algebraic_number_theory_minkowski hξ.2 Z (Sum.elim Z V) (fun _ => rfl) morphism_evaluation_at_points hY hka ⟨o, ho⟩
    have d₂ := dist_squared_bound_algebraic_number_theory_minkowski neg_varpi_le_xi.2 (fun α ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (Z α ω))
      (fun α ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (Sum.elim Z V α ω)) (fun _ => rfl) hZ' hY' hka
          (Fin.last o)
    beta_reduce at d₁ d₂
    simp only [Fin.val_last] at d₁ d₂
    have m₁ := mass_smul hξ.2 _ hY hka ⟨o, ho⟩
    have m₂ := mass_smul neg_varpi_le_xi.2 _ hY' hka (Fin.last o)
    beta_reduce at m₁ m₂
    have T_r_determine_point : ξ (Sum.elim Z V) (base_matrix_construction a k s) (select_component_at_index ⟨o, ho⟩ (uniform_option_vector (N + 1))) =
        index_map_x (fun α ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (Sum.elim Z V α ω)) (base_matrix_construction a k s)
          (select_component_at_index (Fin.last o) (uniform_option_vector (N + 1))) := by
      rw [m₁, m₂]
      congr 1
      have z₁ := rho_vanishes_at_zero hξ.2 _ _ hY lam_ge_100
      have z₂ := rho_vanishes_at_zero neg_varpi_le_xi.2 _ _ hY' lam_ge_100
      beta_reduce at z₁ z₂
      refine free_mf_sum_preservation (fun b => ξ (Sum.elim Z V) (base_matrix_construction a k s) b)
        (fun b => index_map_x (fun α ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (Sum.elim Z V α ω)) (base_matrix_construction a k s) b)
        (fun b b' => hξ.2.add _ _ b b' hY lam_ge_100) (fun b b' => neg_varpi_le_xi.2.add _ _ b b' hY' lam_ge_100)
            (z₁.trans z₂.symm) _ _
        (fun i => ?_) Finset.univ
      have c₁ := rho_indicator_equals_full_matrix hξ.2 _ hY hka ⟨o, ho⟩ i
      have c₂ := rho_indicator_equals_full_matrix neg_varpi_le_xi.2 _ hY' hka (Fin.last o) i
      beta_reduce at c₁ c₂
      rw [c₁, c₂, select_decomposes_constant_one, select_decomposes_constant_one]
      have cf := modified_matrix_has_property hka i (Finset.univ : Finset (A × Fin (m + 1)))
      have y₁ := rho_vanishes_at_zero hξ.2 _ _ hY cf
      have y₂ := rho_vanishes_at_zero neg_varpi_le_xi.2 _ _ hY' cf
      beta_reduce at y₁ y₂
      refine free_mf_sum_preservation (fun b => ξ (Sum.elim Z V) (auxiliary_matrix_construction a k s i Finset.univ) b)
        (fun b => index_map_x (fun α ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (Sum.elim Z V α ω))
            (auxiliary_matrix_construction a k s i Finset.univ) b)
        (fun b b' => hξ.2.add _ _ b b' hY cf) (fun b b' => neg_varpi_le_xi.2.add _ _ b b' hY' cf)
            (y₁.trans y₂.symm) _ _
        (fun α => ?_) Finset.univ
      have r₁ := rho_single_index_reduction hξ.2 _ _ hY cf α ⟨o, ho⟩
      have r₂ := rho_single_index_reduction neg_varpi_le_xi.2 _ _ hY' cf α (Fin.last o)
      beta_reduce at r₁ r₂
      rw [r₁, r₂]
      cases α with
      | none =>
        rw [full_set_row_evaluation]
        have i₁ := rho_linear_combination_evaluation hξ.2 (Sum.elim Z V) hY (integer_sign_vector a i) (.inl a) (by simp [integer_sign_vector])
          (Pi.single ((), ⟨o, ho⟩) 1)
        have i₂ := rho_linear_combination_evaluation neg_varpi_le_xi.2 _ hY' (integer_sign_vector a i) (.inl a) (by simp [integer_sign_vector])
            (Pi.single ((), Fin.last o) 1)
        beta_reduce at i₁ i₂
        rw [i₁.2, i₂.2, S.fst_divisor_height_single ok.pf i₁.1 () ⟨o, ho⟩,
            S.fst_divisor_height_single ok.pf i₂.1 () (Fin.last o),
          Fin.val_last, ← S.S_G_up_compatibility (le_refl (o + 1)) (by omega : o + 1 ≤ m + 1)]
        exact congrArg (S.G (indicator_nnreal_module_map_teichmuller U) (o + 1) (o + 1)) (funext fun ω => by
          simp only [Function.comp_apply, probabilistic_independence_bounds.cast_zmod_eq_cast_hom (by omega : o + 1 ≤ m + 1), map_sum,
              map_mul,
            map_intCast])
      | some j =>
        have leaf : two_column_witt_vector (pair_indicator_matrix_entry k s (i, j)) := by
          refine ⟨.inr (i, j), .inl j.1, j.2, t' j.1 j.2,
              Sum.inr_ne_inl, by simp [pair_indicator_matrix_entry], by simp [pair_indicator_matrix_entry, k, s],
            fun β h₁ h₂ => ?_⟩
          cases β with
          | inl l =>
            have : j.1 ≠ l := fun e => h₂ (by rw [e])
            simp [pair_indicator_matrix_entry, k, this]
          | inr b =>
            have : b ≠ (i, j) := fun e => h₁ (by rw [e])
            simp [pair_indicator_matrix_entry, this]
        exact (h_extra_12 o ho ξ index_map_x hξ neg_varpi_le_xi (Sum.elim Z V)
            (Matrix.of fun _ : Unit => pair_indicator_matrix_entry k s (i, j)) hY
          (coeff_zero_nonzero_implies _ (.inr (i, j)) (by simp [pair_indicator_matrix_entry])) leaf).symm
    rw [T_r_determine_point] at d₁
    set x := ξ Z (Matrix.of fun _ : Unit => indicator_plus_adjacency_sum a k s) (Pi.single ((), ⟨o, ho⟩) 1)
    set x' := index_map_x (fun α ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (Z α ω))
        (Matrix.of fun _ : Unit => indicator_plus_adjacency_sum a k s)
      (Pi.single ((), Fin.last o) 1)
    set M := index_map_x (fun α ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (Sum.elim Z V α ω)) (base_matrix_construction a k s)
      (select_component_at_index (Fin.last o) (uniform_option_vector (N + 1)))
    have triangular_map : dist x' x ≤ dist x' M + dist x M :=
        (dist_triangle x' M x).trans_eq (by rw [dist_comm M x])
    have two : ∀ d d₁ d₂ C : ℝ, 0 ≤ d → 0 ≤ d₁ → 0 ≤ d₂ → d ≤ d₁ + d₂ → d₁ ^ 2 = C → d₂ ^ 2 = C →
        d ^ 2 ≤ 4 * C :=
      fun d d₁ d₂ C h h₁ h₂ h₃ e₁ e₂ => by nlinarith [sq_nonneg (d₁ - d₂)]
    exact two _ _ _ _ dist_nonneg dist_nonneg dist_nonneg triangular_map d₂ d₁
  by_contra kernel_nonzero
  have hd : 0 < dist (index_map_x (fun α ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (Z α ω))
      (Matrix.of fun _ : Unit => indicator_plus_adjacency_sum a k s)
      (Pi.single ((), Fin.last o) 1)) (ξ Z (Matrix.of fun _ : Unit => indicator_plus_adjacency_sum a k s)
          (Pi.single ((), ⟨o, ho⟩) 1)) ^ 2 :=
    pow_pos (dist_pos.2 kernel_nonzero) 2
  obtain ⟨N, hN⟩ := exists_nat_gt
    (4 * (((o : ℝ) + 1) * inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U) * Fintype.card (A × Fin (m + 1))) /
      dist (index_map_x (fun α ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (Z α ω))
          (Matrix.of fun _ : Unit => indicator_plus_adjacency_sum a k s)
        (Pi.single ((), Fin.last o) 1)) (ξ Z (Matrix.of fun _ : Unit => indicator_plus_adjacency_sum a k s)
            (Pi.single ((), ⟨o, ho⟩) 1)) ^ 2)
  rw [div_lt_iff₀ hd] at hN
  have e := key N
  rw [show ∀ c : ℝ, 4 * (((o : ℝ) + 1) * inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U) * (c / (N + 1))) =
      4 * (((o : ℝ) + 1) * inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U) * c) / (N + 1) from fun c => by ring,
    le_div_iff₀ (by positivity)] at e
  nlinarith

end bounded_height_framework.algebraic_number_theory_minkowski
