module

public import Proofs.finset_extension_partition
public import Proofs.entropy_constrained_bound

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_fiber_sigma
open flat_instance_indexed_norm_entropy_fiber
open Flat (eval_subst_valuation)
variable (F : Flat) (a : flat_instance_indexed_norm_entropy_fiber) {M : Type} (v₀ : a.V) (c : a.X v₀ → M)

open Classical in
theorem tree_nonzero_coloring_unique {a : flat_instance_indexed_norm_entropy_fiber} {v₀ : a.V} {c : a.X v₀ → M} {n : ℕ} {k : M → ℕ}
    {z : ∀ v, Fin n → a.X v} (hz : (approximation_step_frobenius_approximation_convergence a v₀ c n k).T z ≠ 0) : min_as_double_indicator_sum c (z v₀) = k ∧ power_2 n a.T z ≠ 0 :=
        by
  dsimp only [approximation_step_frobenius_approximation_convergence] at hz
  split_ifs at hz with h
  exacts [⟨h, hz⟩, absurd rfl hz]

theorem tree_weight_bound (ha : a.T ≠ 0) {n : ℕ} {k : M → ℕ} (h : (approximation_step_frobenius_approximation_convergence a v₀ c n k).T ≠ 0) :
    (approximation_step_frobenius_approximation_convergence a v₀ c n k).flat_energy F ≤ n * a.flat_energy F :=
  (field_lifting_and_implicit_function.dominates_entropy_le F (field_lifting_and_implicit_function.of_finite_fibers_x (a := approximation_step_frobenius_approximation_convergence a v₀ c n k) (b := pow a n) id (fun _ => rfl)
    (fun v x => ∀ h : v = v₀, min_as_double_indicator_sum c (h ▸ x) = k) (fun _ x => x) (fun _ hz => ite_eq_left (hz v₀
        rfl))
    (fun _ hz v boolean_component_weight => by subst v; exact (tree_nonzero_coloring_unique hz).1) fun _ _ => le_rfl) h).trans (pow_linear F
        ha n).le

theorem tree_potential_shift_additive (g : a.X v₀ → ℝ) (x : ∀ v, a.X v) : (a.add_vertex_weight v₀ g).step_integral x = a.step_integral x + g (x v₀) :=
    by
  show ∑ v, (a.wt v (x v) + if h : v = v₀ then g (h ▸ x v) else 0) + a.kronecker_delta_index = ∑ v, a.wt v (x v) +
      a.kronecker_delta_index + _
  rw [sum_add_distrib, sum_dite_eq', ite_eq_left (mem_univ _)]
  ring

variable [Fintype M]

theorem tree_weight_with_coloring_sum (g : M → ℝ) {n : ℕ} {k : M → ℕ} (h : (approximation_step_frobenius_approximation_convergence a v₀ c n k).T ≠ 0) :
    (approximation_step_frobenius_approximation_convergence (a.add_vertex_weight v₀ fun x => g (c x)) v₀ c n k).flat_energy F = (approximation_step_frobenius_approximation_convergence a v₀ c n k).flat_energy F + ∑ m, k m * g m := by
  have e (z : ∀ v, Fin n → a.X v) (hz : (approximation_step_frobenius_approximation_convergence a v₀ c n k).T z ≠ 0) :
      (approximation_step_frobenius_approximation_convergence (a.add_vertex_weight v₀ fun x => g (c x)) v₀ c n k).step_integral z = ((approximation_step_frobenius_approximation_convergence a v₀ c n k).up (∑ m, k m * g
          m)).step_integral z := by
    rw [show ((approximation_step_frobenius_approximation_convergence a v₀ c n k).up _).step_integral z = (pow a n).step_integral z + _ from (add_assoc _ _ _).symm]
    change (pow (a.add_vertex_weight v₀ fun x => g (c x)) n).step_integral z = _
    rw [pow_decomposition]
    refine (pow_decomposition (a.add_vertex_weight v₀ fun x => g (c x)) n z).trans ?_
    refine (sum_congr rfl fun i _ => tree_potential_shift_additive a v₀ (fun x => g (c x)) fun v => z v i).trans ?_
    rw [sum_add_distrib, fiber_count_sum_reindexing c (z v₀) g, (tree_nonzero_coloring_unique hz).1]
    simp only [mul_comm]
  have s₁ : (approximation_step_frobenius_approximation_convergence (a.add_vertex_weight v₀ fun x => g (c x)) v₀ c n k).field_lifting_and_implicit_function ((approximation_step_frobenius_approximation_convergence a v₀ c n k).up (∑ m, k m * g
      m)) :=
    field_lifting_and_implicit_function.of_finite_fibers_x id (fun _ => rfl) (fun _ _ => True) (fun _ x => x) (fun _ _ => rfl) (fun _ _ _ =>
        ⟨⟩)
      fun z hz => (e z hz).le
  have s₂ : ((approximation_step_frobenius_approximation_convergence a v₀ c n k).up (∑ m, k m * g m)).field_lifting_and_implicit_function (approximation_step_frobenius_approximation_convergence (a.add_vertex_weight v₀ fun x => g (c x)) v₀ c n
      k) :=
    field_lifting_and_implicit_function.of_finite_fibers_x id (fun _ => rfl) (fun _ _ => True) (fun _ x => x) (fun _ _ => rfl) (fun _ _ _ =>
        ⟨⟩)
      fun z hz => (e z hz).ge
  exact le_antisymm ((field_lifting_and_implicit_function.dominates_entropy_le F s₁ h).trans_eq (add_assoc _ _ _).symm)
    ((add_assoc _ _ _).trans_le (field_lifting_and_implicit_function.dominates_entropy_le F s₂ h))

variable (Y : M → flat_instance_indexed_norm_entropy_fiber)

theorem tree_split_potential_decomposition (z : ∀ v, (a.extend_by_choice v₀ c Y).X v) : (a.extend_by_choice v₀ c Y).step_integral z =
    a.step_integral (fun v => z (.inl v)) +
      ((Y (c (z (.inl v₀)))).kronecker_delta_index + ∑ p : Σ m, (Y m).V, (z (.inr p)).elim 0 ((Y p.1).wt p.2)) := by
  have e := tree_potential_shift_additive a v₀ (fun x => (Y (c x)).kronecker_delta_index) fun v => z (.inl v)
  refine (congrArg (· + a.kronecker_delta_index) (Fintype.sum_sum_type fun v => (a.extend_by_choice v₀ c Y).wt v (z v))).trans ?_
  exact (add_right_comm _ _ _).trans ((congrArg (· + _) e).trans (add_assoc _ _ _))

variable {a v₀ c Y} {n : ℕ} {k : M → ℕ} {z : ∀ v, Fin n → (a.extend_by_choice v₀ c Y).X v}

theorem pattern (hz : (approximation_step_frobenius_approximation_convergence (a.extend_by_choice v₀ c Y) (.inl v₀) c n k).T z ≠ 0) :
    (∀ m, #(support_pair (fun i => c (z (.inl v₀) i)) m) = k m) ∧
      ∀ (p : Σ m, (Y m).V) i, z (.inr p) i ≠ none ↔ i ∈ support_pair (fun i => c (z (.inl v₀) i)) p.1 := by
  obtain ⟨h1, h2⟩ := tree_nonzero_coloring_unique hz
  refine ⟨congrFun h1, fun p i => ?_⟩
  exact (extend_by_index_nonzero_iff_eq (right_ne_zero_of_mul (prod_ne_zero_iff.1 h2 i (mem_univ _)))
      p).trans
    (mem_filter_iff_eq (ω := fun i => c (z (.inl v₀) i))).symm

private theorem finset_card_transport {A n k} {P P' : Finset (Fin n)} {h : #P = k} {h' : #P' = k} {η : _ →
    Option A}
    {ξ} (e : P = P') (hc : supported_on_finset P h η ξ) : supported_on_finset P' h' η ξ := by
  subst e; exact hc

private theorem eq_of_T_nonzero_and_section (hz : (approximation_step_frobenius_approximation_convergence (a.extend_by_choice v₀ c Y) (.inl v₀) c n k).T z ≠ 0) {ω : Fin n → M}
    (hω : ∀ i, c (z (.inl v₀) i) = ω i) {p P} {hP : #P = k p.1} {ξ}
    (hc : supported_on_finset P hP (z (.inr p)) ξ) : P = support_pair ω p.1 := by
  ext i
  exact (hc.extend_iff_mem i).symm.trans (((pattern hz).2 p i).trans (by simp only [mem_filter_iff_eq, hω]))

variable (h : ∀ m, #(support_pair (fun i => c (z (.inl v₀) i)) m) = k m)
  {ξ : ∀ p : Σ m, (Y m).V, Fin (k p.1) → (Y p.1).X p.2}
  (hc : ∀ p, supported_on_finset (support_pair (fun i => c (z (.inl v₀) i)) p.1) (h p.1) (z (.inr p)) (ξ p))
include hc

theorem T_decomposition_mul : (approximation_step_frobenius_approximation_convergence (a.extend_by_choice v₀ c Y) (.inl v₀) c n k).T z =
    (approximation_step_frobenius_approximation_convergence a v₀ c n k).T (fun v => z (.inl v)) * (iInf_mem_x fun m => pow (Y m) (k m)).T ξ := by
  have hk : min_as_double_indicator_sum c (z (.inl v₀)) = k := funext h
  simp only [power_2, ite_eq_left hk, flat_instance_indexed_norm_entropy_fiber.extend_by_choice, prod_mul_distrib]
  congr 1
  exact prod_T_eq_T_of_pow Y h hc

theorem decomposition_add : (approximation_step_frobenius_approximation_convergence (a.extend_by_choice v₀ c Y) (.inl v₀) c n k).step_integral z =
    (approximation_step_frobenius_approximation_convergence a v₀ c n k).step_integral (fun v => z (.inl v)) + (iInf_mem_x fun m => pow (Y m) (k m)).step_integral ξ := by
  refine (pow_decomposition (a.extend_by_choice v₀ c Y) n z).trans ((sum_congr rfl fun i _ => tree_split_potential_decomposition a v₀ c Y
      _).trans ?_)
  exact sum_add_distrib.trans (congrArg₂ (· + ·) (pow_decomposition a n _).symm (sum_weight_eq_weight_of_pow Y h hc))

omit hc
variable (a v₀ c Y n k)

theorem mul_leq_modified :
    ((approximation_step_frobenius_approximation_convergence a v₀ c n k).mul (iInf_mem_x fun m => pow (Y m) (k m))).field_lifting_and_implicit_function (approximation_step_frobenius_approximation_convergence (a.extend_by_choice v₀ c Y) (.inl v₀) c n
        k) := by
  refine field_lifting_and_implicit_function.relation_via_coupling_and_uniqueness ⟨(a.extend_by_choice v₀ c Y).V, (a.extend_by_choice v₀ c Y).y, id, id, fun _ => rfl, fun _ => rfl,
    fun s x x' => match s with
      | .inl v => x (.inl v) = x' (.inl v)
      | .inr p => ∃ P h, supported_on_finset P h (x' (.inr p)) (x (.inr p)),
    by rintro (v | p) x₁ x₂ x₁' x₂' h h' <;> dsimp only <;> rw [h _ rfl, h' _ rfl]⟩ ?_ ?_ ?_
  · intro x x' hx' hA
    have hc p : supported_on_finset (support_pair (fun i => c (x' (.inl v₀) i)) p.1) ((pattern hx').1 p.1) (x' (.inr p)) (x
        (.inr p)) := by
      obtain ⟨P, hP, hc⟩ := hA (.inr p)
      exact finset_card_transport (eq_of_T_nonzero_and_section hx' (fun _ => rfl) hc) hc
    have e : (fun v => x' (.inl v)) = fun v => x (.inl v) := funext fun v => (hA (.inl v)).symm
    rw [T_decomposition_mul _ hc, decomposition_add _ hc, e, mul_eval_add]
    exact ⟨rfl, le_rfl⟩
  · intro x x₁ x₂ h₁ h₂ hA₁ hA₂
    have e₁ : ∀ v, x (.inl v) = x₁ (.inl v) := fun v => hA₁ (.inl v)
    have e₂ : ∀ v, x (.inl v) = x₂ (.inl v) := fun v => hA₂ (.inl v)
    funext v
    rcases v with v | p
    · rw [← e₁, ← e₂]
    · obtain ⟨P₁, hP₁, hc₁⟩ := hA₁ (.inr p)
      obtain ⟨P₂, hP₂, hc₂⟩ := hA₂ (.inr p)
      obtain rfl := eq_of_T_nonzero_and_section (ω := fun i => c (x (.inl v₀) i)) h₁ (fun i => by rw [e₁]) hc₁
      obtain rfl := eq_of_T_nonzero_and_section (ω := fun i => c (x (.inl v₀) i)) h₂ (fun i => by rw [e₂]) hc₂
      exact hc₁.supported_on_finset_eta_unique hc₂
  · intro x hx
    have hk : ∀ m, #(support_pair (fun i => c (x (.inl v₀) i)) m) = k m :=
      congrFun (tree_nonzero_coloring_unique (left_ne_zero_of_mul hx)).1
    choose η hη using fun p : Σ m, (Y m).V => exists_extend_from_fin_k (hk p.1) (x (.inr p))
    let x' : ∀ v, Fin n → (a.extend_by_choice v₀ c Y).X v := fun s => match s with
      | .inl v => x (.inl v)
      | .inr p => η p
    refine ⟨x', ?_, fun s => ?_⟩
    · rw [T_decomposition_mul (z := x') hk hη]; exact hx
    · rcases s with v | p
      exacts [rfl, ⟨_, _, hη p⟩]

open Classical in
def fiber_construction_flat_instance_fiber_sigma : flat_instance_indexed_norm_entropy_fiber := a.tensor_X_extension v₀ c fun p : Σ m, (Y m).V => (Y p.1).y p.2

variable {a v₀ c Y n k} in
theorem section_determined_by_c {x : ∀ v, Fin n → (fiber_construction_flat_instance_fiber_sigma a v₀ c Y).X v}
    (hx : (approximation_step_frobenius_approximation_convergence (fiber_construction_flat_instance_fiber_sigma a v₀ c Y) (.inl v₀) c n k).T x ≠ 0) (p : Σ m, (Y m).V) :
    x (.inr p) = fun i => c (x (.inl v₀) i) := by
  funext i
  by_contra kernel_nonzero_2
  exact prod_ne_zero_iff.1 (tree_nonzero_coloring_unique hx).2 i (mem_univ _) (ite_eq_right fun h' => kernel_nonzero_2 (h' p))

variable {a v₀ c Y n k} in
theorem T_of_full_section_equals_base {x : ∀ v, Fin n → (fiber_construction_flat_instance_fiber_sigma a v₀ c Y).X v}
    (hx : ∀ p, x (.inr p) = fun i => c (x (.inl v₀) i)) :
    (approximation_step_frobenius_approximation_convergence (fiber_construction_flat_instance_fiber_sigma a v₀ c Y) (.inl v₀) c n k).T x = (approximation_step_frobenius_approximation_convergence a v₀ c n k).T fun v => x (.inl v) := by
  dsimp only [approximation_step_frobenius_approximation_convergence]
  congr 1
  exact prod_congr rfl fun i _ => ite_eq_left fun p => congrFun (hx p) i

open Classical in
theorem of_full_section_equals_base (x : ∀ v, Fin n → (fiber_construction_flat_instance_fiber_sigma a v₀ c Y).X v) :
    (approximation_step_frobenius_approximation_convergence (fiber_construction_flat_instance_fiber_sigma a v₀ c Y) (.inl v₀) c n k).step_integral x = (approximation_step_frobenius_approximation_convergence a v₀ c n k).step_integral fun v => x (.inl v) :=
  (pow_decomposition (fiber_construction_flat_instance_fiber_sigma a v₀ c Y) n x).trans ((sum_congr rfl fun _ _ => extend_of a v₀ c _ _).trans
    (pow_decomposition a n _).symm)

theorem modified_product : (approximation_step_frobenius_approximation_convergence (a.extend_by_choice v₀ c Y) (.inl v₀) c n k).field_lifting_and_implicit_function
    ((approximation_step_frobenius_approximation_convergence (fiber_construction_flat_instance_fiber_sigma a v₀ c Y) (.inl v₀) c n k).mul (iInf_mem_x fun m => pow (Y m) (k m))) := by
  refine field_lifting_and_implicit_function.relation_via_coupling_and_uniqueness ⟨(a.extend_by_choice v₀ c Y).V, (a.extend_by_choice v₀ c Y).y, id, Sum.elim id Sum.inr, fun _ =>
      rfl,
    by rintro ((v | p) | p) <;> rfl,
    fun s x x' => match s with
      | .inl v => x (.inl v) = x' (.inl (.inl v))
      | .inr p => ∃ h, supported_on_finset (support_pair (x' (.inl (.inr p))) p.1) h (x (.inr p)) (x' (.inr p)),
    by
      rintro (v | p) x₁ x₂ x₁' x₂' h h' <;> dsimp only
      · rw [h _ rfl, h' (.inl (.inl v)) rfl]
      · rw [h _ rfl, h' (.inl (.inr p)) rfl, h' (.inr p) rfl]⟩ ?_ ?_ ?_
  · intro x x' hx' hA
    have e : ∀ v, x (.inl v) = x' (.inl (.inl v)) := fun v => hA (.inl v)
    have hs := section_determined_by_c (left_ne_zero_of_mul hx')
    have hk : ∀ m, #(support_pair (fun i => c (x (.inl v₀) i)) m) = k m :=
      congrFun ((e v₀).symm ▸ (tree_nonzero_coloring_unique (left_ne_zero_of_mul hx')).1)
    have hc p : supported_on_finset (support_pair (fun i => c (x (.inl v₀) i)) p.1) (hk p.1) (x (.inr p)) (x' (.inr p)) :=
        by
      obtain ⟨h, hc⟩ := hA (.inr p)
      refine finset_card_transport ?_ hc
      rw [hs p, ← e]
      rfl
    have e' := funext e
    refine ⟨?_, ?_⟩
    · rw [T_decomposition_mul hk hc, e']
      exact congrArg (· * _) (T_of_full_section_equals_base (x := fun v => x' (.inl v)) hs).symm
    · rw [decomposition_add hk hc, mul_eval_add, e']
      exact (congrArg (· + _) (of_full_section_equals_base a v₀ c Y n k fun v => x' (.inl v)).symm).le
  · intro x x₁ x₂ h₁ h₂ hA₁ hA₂
    have e₁ : ∀ v, x (.inl v) = x₁ (.inl (.inl v)) := fun v => hA₁ (.inl v)
    have e₂ : ∀ v, x (.inl v) = x₂ (.inl (.inl v)) := fun v => hA₂ (.inl v)
    have s₁ := section_determined_by_c (left_ne_zero_of_mul h₁)
    have s₂ := section_determined_by_c (left_ne_zero_of_mul h₂)
    funext v
    rcases v with (v | p) | p
    · rw [← e₁, ← e₂]
    · rw [s₁, s₂, ← e₁, ← e₂]
    · obtain ⟨h₁', hc₁⟩ := hA₁ (.inr p)
      obtain ⟨h₂', hc₂⟩ := hA₂ (.inr p)
      have nonvanishing_product_lambda_action_and_filtration : support_pair (x₁ (.inl (.inr p))) p.1 = support_pair (x₂ (.inl (.inr p))) p.1 := by
        rw [s₁ p, s₂ p, ← e₁, ← e₂]
      exact (finset_card_transport nonvanishing_product_lambda_action_and_filtration hc₁).supported_on_finset_xi_unique hc₂
  · intro x hx
    obtain ⟨hk, hpat⟩ := pattern hx
    choose ξ hξ using fun p : Σ m, (Y m).V => exists_extend_from_option (hk p.1) (hpat p)
    let x' : ∀ v, ((approximation_step_frobenius_approximation_convergence (fiber_construction_flat_instance_fiber_sigma a v₀ c Y) (.inl v₀) c n k).mul (iInf_mem_x fun m => pow (Y m) (k m))).X v
        :=
      fun s => match s with
        | .inl (.inl v) => x (.inl v)
        | .inl (.inr _) => fun i => c (x (.inl v₀) i)
        | .inr p => ξ p
    refine ⟨x', ?_, fun s => ?_⟩
    · have := T_decomposition_mul hk hξ ▸ hx
      exact (congrArg (· * _) (T_of_full_section_equals_base (x := fun v => x' (.inl v)) fun _ => rfl)).trans_ne this
    · rcases s with v | p
      exacts [rfl, ⟨hk p.1, hξ p⟩]

private theorem pow_T_nonzero {b : flat_instance_indexed_norm_entropy_fiber} (hb : b.T ≠ 0) (m : ℕ) : (pow b m).T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hb
  exact Function.ne_iff.2 ⟨fun v _ => x v, by simp only [power_2, prod_const]; exact pow_ne_zero _ hx⟩

private theorem mul_T_nonzero_left {b b' : flat_instance_indexed_norm_entropy_fiber} (h : (b.mul b').T ≠ 0) : b.T ≠ 0 := fun h0 =>
  h (funext fun x => show b.T _ * _ = 0 by rw [h0]; exact zero_mul _)

variable {a Y} (ha : a.T ≠ 0) (hY : ∀ m, (Y m).T ≠ 0)
include hY

theorem power_product_T_nonzero : (iInf_mem_x fun m => pow (Y m) (k m)).T ≠ 0 :=
  sigma_T_nonzero fun m => pow_T_nonzero (hY m) _

theorem power_product_formula : (iInf_mem_x fun m => pow (Y m) (k m)).flat_energy F = ∑ m, k m * (Y m).flat_energy F :=
  (sigma_sum_x F _ fun m => pow_T_nonzero (hY m) _).trans (sum_congr rfl fun m _ => pow_linear F (hY m) _)

include ha

theorem modified_structure_T_nonzero : (a.extend_by_choice v₀ c Y).T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
  choose y hy using fun m => Function.ne_iff.1 (hY m)
  classical
  refine Function.ne_iff.2 ⟨fun s => match s with
    | .inl v => x v
    | .inr p => if p.1 = c (x v₀) then some (y p.1 p.2) else none, ?_⟩
  exact (congrArg (a.T x * ·) (t_expansion (x := y _) (fun j l hj => ite_eq_right hj)
    fun l => ite_eq_left rfl)).trans_ne (_root_.mul_ne_zero hx (hy _))

theorem bound_by_modified : (a.add_vertex_weight v₀ fun x => (Y (c x)).flat_energy F).flat_energy F ≤ (a.extend_by_choice v₀ c Y).flat_energy F := by
  refine entropy_bound_via_truncated_power F (a := a.add_vertex_weight v₀ fun x => (Y (c x)).flat_energy F) ha v₀ c fun n k h => ?_
  replace h : (approximation_step_frobenius_approximation_convergence a v₀ c n k).T ≠ 0 := h
  have hm := flat_instance_fiber_sigma.mul_T_nonzero h (power_product_T_nonzero k hY)
  have hs := mul_leq_modified a v₀ c Y n k
  refine (tree_weight_with_coloring_sum F a v₀ c (fun m => (Y m).flat_energy F) h).trans_le ?_
  rw [← power_product_formula F k hY, ← mul_entropy_additive F h (power_product_T_nonzero k hY)]
  exact (field_lifting_and_implicit_function.dominates_entropy_le F hs hm).trans
    (tree_weight_bound F (a.extend_by_choice v₀ c Y) (.inl v₀) c (modified_structure_T_nonzero v₀ c ha hY) (field_lifting_and_implicit_function.equiv_nonzero_T hs hm))

theorem modified_bound_by :
    (a.extend_by_choice v₀ c Y).flat_energy F ≤ ((fiber_construction_flat_instance_fiber_sigma a v₀ c Y).add_vertex_weight (.inl v₀) fun x => (Y (c x)).flat_energy F).flat_energy F := by
  refine entropy_bound_via_truncated_power F (modified_structure_T_nonzero v₀ c ha hY) (.inl v₀) c fun n k h => ?_
  have hs := modified_product a v₀ c Y n k
  have hl := mul_T_nonzero_left (field_lifting_and_implicit_function.equiv_nonzero_T hs h)
  refine (field_lifting_and_implicit_function.dominates_entropy_le F hs h).trans ?_
  rw [mul_entropy_additive F hl (power_product_T_nonzero k hY), power_product_formula F k hY, ← tree_weight_with_coloring_sum F (fiber_construction_flat_instance_fiber_sigma a v₀ c Y)
      (.inl v₀) c (fun m => (Y m).flat_energy F) hl]
  have ht : (fiber_construction_flat_instance_fiber_sigma a v₀ c Y).T ≠ 0 := by classical exact field_lifting_and_implicit_function.equiv_nonzero_T (extended_structure_satisfies_property a v₀ c _) ha
  exact tree_weight_bound F ((fiber_construction_flat_instance_fiber_sigma a v₀ c Y).add_vertex_weight (.inl v₀) fun x => (Y (c x)).flat_energy F) (.inl v₀) c ht hl

omit ha hY in
theorem commute_flat_instance_fiber_sigma {Q : Type} [Fintype Q] [DecidableEq Q] (q : Q → euclidean_plane) (g : a.X v₀ → ℝ) :
    ((a.tensor_X_extension v₀ c q).add_vertex_weight (.inl v₀) g).field_lifting_and_implicit_function ((a.add_vertex_weight v₀ g).tensor_X_extension v₀ c q) :=
  field_lifting_and_implicit_function.of_finite_fibers_x id (fun _ => rfl) (fun _ _ => True) (fun _ x => x) (fun _ _ => rfl) (fun _ _ _ =>
      trivial)
    fun z _ => ((tree_potential_shift_additive (a.tensor_X_extension v₀ c q) (.inl v₀) g z).trans ((congrArg (· + _) (extend_of a v₀ c
        q z)).trans
      ((tree_potential_shift_additive a v₀ g _).symm.trans (extend_of (a.add_vertex_weight v₀ g) v₀ c q z).symm))).le

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_fiber_sigma
