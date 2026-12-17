module

public import Proofs.finset_supported_partitions
public import Proofs.entropy_disjoint_sum

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_fiber_sigma
open flat_instance_indexed_norm_entropy_fiber
open Flat (eval_subst_valuation)
variable (F : Flat) (a : flat_instance_indexed_norm_entropy_fiber) {M : Type} (v₀ : a.V) (c : a.X v₀ → M)

open Classical in
theorem nonzero_T_implies_color_match_and_nonzero {a : flat_instance_indexed_norm_entropy_fiber} {v₀ : a.V} {c : a.X v₀ → M} {n : ℕ} {k : M → ℕ} {z : ∀ v, Fin n → a.X v}
    (hz : (approximation_step_frobenius_approximation_convergence a v₀ c n k).T z ≠ 0) : complexity_card_filter c (z v₀) = k ∧ power_2 n a.T z ≠ 0 := ite_ne_right_iff.1 hz

theorem pow_is_valid_configuration (n : ℕ) (k : M → ℕ) : (approximation_step_frobenius_approximation_convergence a v₀ c n k).field_lifting_and_implicit_function (pow a n) := by
  refine field_lifting_and_implicit_function.via_predicate_support (a := approximation_step_frobenius_approximation_convergence a v₀ c n k) (b := pow a n) id (fun _ => rfl)
    (fun v x => ∀ h : v = v₀, complexity_card_filter c (h ▸ x) = k) (fun _ x => x) (fun z hz => ite_eq_left (hz v₀ rfl))
    (fun z hz v h => ?_) fun _ _ => le_rfl
  cases h
  exact (nonzero_T_implies_color_match_and_nonzero hz).1

theorem bound_by_n_times_base (ha : a.T ≠ 0) {n : ℕ} {k : M → ℕ} (h : (approximation_step_frobenius_approximation_convergence a v₀ c n k).T ≠ 0) :
    (approximation_step_frobenius_approximation_convergence a v₀ c n k).flat_energy F ≤ n * a.flat_energy F :=
  (field_lifting_and_implicit_function.counting_at_N_bound F (pow_is_valid_configuration a v₀ c n k) h).trans_eq (pow_weighted_count_linear F ha n)

theorem eval_real_extension_additive (g : a.X v₀ → ℝ) (x : ∀ v, a.X v) : (a.add_vertex_weight v₀ g).step_integral x = a.step_integral x + g (x v₀) := by
  have : (a.add_vertex_weight v₀ g).step_integral x = ∑ v, (a.wt v (x v) + if h : v = v₀ then g (h ▸ x v) else 0) + a.kronecker_delta_index := rfl
  rw [this, sum_add_distrib, sum_dite_eq', ite_eq_left (mem_univ _), step_integral, add_right_comm]

variable [Fintype M]

theorem additive_under_color_weight (g : M → ℝ) {n : ℕ} {k : M → ℕ} (h : (approximation_step_frobenius_approximation_convergence a v₀ c n k).T ≠ 0) :
    (approximation_step_frobenius_approximation_convergence (a.add_vertex_weight v₀ fun x => g (c x)) v₀ c n k).flat_energy F = (approximation_step_frobenius_approximation_convergence a v₀ c n k).flat_energy F + ∑ m, k m * g m := by
  classical
  have h_sum_bound_5 (z : ∀ v, Fin n → a.X v) (hz : (approximation_step_frobenius_approximation_convergence a v₀ c n k).T z ≠ 0) :
      (pow (a.add_vertex_weight v₀ fun x => g (c x)) n).step_integral z = (pow a n).step_integral z + ∑ m, k m * g m := by
    refine (pow_fiberwise_sum ..).trans <| (sum_congr rfl fun i _ => eval_real_extension_additive a v₀ _ _).trans ?_
    rw [sum_add_distrib, pow_fiberwise_sum, fiber_count_sum_decomposition c (z v₀) g, (nonzero_T_implies_color_match_and_nonzero hz).1]
    exact congrArg₂ (· + ·) rfl (sum_congr rfl fun _ _ => mul_comm ..)
  have h1 : (approximation_step_frobenius_approximation_convergence (a.add_vertex_weight v₀ fun x => g (c x)) v₀ c n k).field_lifting_and_implicit_function ((approximation_step_frobenius_approximation_convergence a v₀ c n k).up (∑ m, k m * g m)) :=
    field_lifting_and_implicit_function.via_predicate_support (a := approximation_step_frobenius_approximation_convergence (a.add_vertex_weight v₀ fun x => g (c x)) v₀ c n k) id (fun _ => rfl) (fun _ _ => True) (fun _ x => x)
      (fun _ _ => rfl) (fun _ _ _ => trivial) fun z hz => ((h_sum_bound_5 z hz).trans (add_assoc ..)).le
  have h2 : ((approximation_step_frobenius_approximation_convergence a v₀ c n k).up (∑ m, k m * g m)).field_lifting_and_implicit_function (approximation_step_frobenius_approximation_convergence (a.add_vertex_weight v₀ fun x => g (c x)) v₀ c n k) :=
    field_lifting_and_implicit_function.via_predicate_support (b := approximation_step_frobenius_approximation_convergence (a.add_vertex_weight v₀ fun x => g (c x)) v₀ c n k) id (fun _ => rfl) (fun _ _ => True) (fun _ x => x)
      (fun _ _ => rfl) (fun _ _ _ => trivial) fun z hz => ((h_sum_bound_5 z hz).trans (add_assoc ..)).ge
  exact (le_antisymm (field_lifting_and_implicit_function.counting_at_N_bound F h1 h) (field_lifting_and_implicit_function.counting_at_N_bound F h2 h)).trans (add_assoc ..).symm

variable (Y : M → flat_instance_indexed_norm_entropy_fiber)

theorem eval_general_decomposition (z : ∀ v, (a.extend_by_choice v₀ c Y).X v) : (a.extend_by_choice v₀ c Y).step_integral z = a.step_integral (fun v => z (.inl v)) +
    ((Y (c (z (.inl v₀)))).kronecker_delta_index + ∑ p : Σ m, (Y m).V, (z (.inr p)).elim 0 ((Y p.1).wt p.2)) := by
  have : (a.extend_by_choice v₀ c Y).step_integral z = ∑ v : a.V ⊕ Σ m, (Y m).V, (a.extend_by_choice v₀ c Y).wt v (z v) + a.kronecker_delta_index := rfl
  rw [this, Fintype.sum_sum_type, add_right_comm, ← add_assoc]
  exact congrArg (· + _) (eval_real_extension_additive a v₀ (fun x => (Y (c x)).kronecker_delta_index) fun v => z (.inl v))

variable {a v₀ c Y} {n : ℕ} {k : M → ℕ} {z : ∀ v, Fin n → (a.extend_by_choice v₀ c Y).X v}

theorem pattern (hz : (approximation_step_frobenius_approximation_convergence (a.extend_by_choice v₀ c Y) (.inl v₀) c n k).T z ≠ 0) :
    (∀ m, #(support_pair (fun i => c (z (.inl v₀) i)) m) = k m) ∧
      ∀ (p : Σ m, (Y m).V) i, z (.inr p) i ≠ none ↔ i ∈ support_pair (fun i => c (z (.inl v₀) i)) p.1 := by
  obtain ⟨h1, h2⟩ := nonzero_T_implies_color_match_and_nonzero hz
  refine ⟨congrFun h1, fun p i => ?_⟩
  rw [mem_fiber_set]
  exact support_characterization_flat_instance_fiber_sigma (right_ne_zero_of_mul (prod_ne_zero_iff.1 h2 i (mem_univ i))) p

variable (h : ∀ m, #(support_pair (fun i => c (z (.inl v₀) i)) m) = k m)
  {ξ : ∀ p : Σ m, (Y m).V, Fin (k p.1) → (Y p.1).X p.2}
  (hc : ∀ p, supported_on_finset (support_pair (fun i => c (z (.inl v₀) i)) p.1) (h p.1) (z (.inr p)) (ξ p))
include hc

theorem T_multiplicative_under_expansion : (approximation_step_frobenius_approximation_convergence (a.extend_by_choice v₀ c Y) (.inl v₀) c n k).T z =
    (approximation_step_frobenius_approximation_convergence a v₀ c n k).T (fun v => z (.inl v)) * (Sub_prod fun m => pow (Y m) (k m)).T ξ := by
  refine (ite_eq_left (funext h)).trans (prod_mul_distrib.trans (congrArg₂ (· * ·) ?_ (prod_T_identity Y h hc)))
  exact (ite_eq_left (funext h)).symm

theorem additive_under_expansion : (approximation_step_frobenius_approximation_convergence (a.extend_by_choice v₀ c Y) (.inl v₀) c n k).step_integral z =
    (approximation_step_frobenius_approximation_convergence a v₀ c n k).step_integral (fun v => z (.inl v)) + (Sub_prod fun m => pow (Y m) (k m)).step_integral ξ := by
  refine (pow_fiberwise_sum (a.extend_by_choice v₀ c Y) n z).trans <| (sum_congr rfl fun i _ => eval_general_decomposition a v₀ c Y _).trans ?_
  exact sum_add_distrib.trans (congrArg₂ (· + ·) (pow_fiberwise_sum a n _).symm (sum_weight_identity Y h hc))

omit hc
variable (a v₀ c Y n k)

theorem mul_expansion :
    ((approximation_step_frobenius_approximation_convergence a v₀ c n k).mul (Sub_prod fun m => pow (Y m) (k m))).field_lifting_and_implicit_function (approximation_step_frobenius_approximation_convergence (a.extend_by_choice v₀ c Y) (.inl v₀) c n k) := by
  classical
  have key {z : ∀ v, Fin n → (a.extend_by_choice v₀ c Y).X v} (hz : (approximation_step_frobenius_approximation_convergence (a.extend_by_choice v₀ c Y) (.inl v₀) c n k).T z ≠ 0)
      {p : Σ m, (Y m).V} {ξ} (hξ : ∃ P h, supported_on_finset P h (z (.inr p)) ξ) :
      supported_on_finset (support_pair (fun i => c (z (.inl v₀) i)) p.1) ((pattern hz).1 p.1) (z (.inr p)) ξ := by
    obtain ⟨P, h, hP⟩ := hξ
    obtain rfl : P = support_pair (fun i => c (z (.inl v₀) i)) p.1 :=
      Finset.ext fun i => (hP.supported_on_finset_iff_mem i).symm.trans ((pattern hz).2 p i)
    exact hP
  refine field_lifting_and_implicit_function.criterion ⟨(a.extend_by_choice v₀ c Y).V, (a.extend_by_choice v₀ c Y).y, id, id, fun _ => rfl, fun _ => rfl,
    Sum.rec (fun v x z => z (.inl v) = x (.inl v)) fun p x z => ∃ P h, supported_on_finset P h (z (.inr p)) (x (.inr p)), ?_⟩
    (fun x z hz hA => ?_) (fun x z z' hz hz' hA hA' => ?_) fun x hx => ?_
  · rintro (v | p) x₁ x₂ z₁ z₂ h h'
    · exact congrArg₂ Eq (h' _ rfl) (h _ rfl)
    · exact congrArg₂ (fun η ξ => ∃ P h, supported_on_finset P h η ξ) (h' (.inr p) rfl) (h (.inr p) rfl)
  · have hx : (fun v => x (.inl v)) = fun v => z (.inl v) := funext fun v => (hA (.inl v)).symm
    have hc := fun p => key hz (hA (.inr p))
    exact ⟨((T_multiplicative_under_expansion _ hc).trans (congrArg (· * _) (congrArg _ hx.symm))).symm,
      ((additive_under_expansion _ hc).trans <| Eq.symm <| (mul_expectation ..).trans (congrArg (· + _) (congrArg _ hx))).ge⟩
  · funext o
    rcases o with v | p
    · exact (hA (.inl v)).trans (hA' (.inl v)).symm
    · have h1 := key hz (hA (.inr p))
      have h2 := key hz' (hA' (.inr p))
      have e : z (.inl v₀) = z' (.inl v₀) := (hA (.inl v₀)).trans (hA' (.inl v₀)).symm
      simp only [e] at h1
      exact h1.supported_on_finset_eta_unique h2
  · have h : ∀ m, #(support_pair (fun i => c (x (.inl v₀) i)) m) = k m :=
      congrFun (nonzero_T_implies_color_match_and_nonzero (left_ne_zero_of_mul hx)).1
    choose η hη using fun p : Σ m, (Y m).V => supported_on_finset_exists_eta (h p.1) (x (.inr p))
    let z : ∀ v, Fin n → (a.extend_by_choice v₀ c Y).X v := Sum.rec (fun v => x (.inl v)) η
    refine ⟨z, (T_multiplicative_under_expansion (z := z) h hη).trans_ne hx, ?_⟩
    rintro (v | p)
    · exact rfl
    · exact ⟨_, _, hη p⟩

open Classical in
def fiber_construction_flat_instance_fiber_sigma : flat_instance_indexed_norm_entropy_fiber := a.flat_glue_vertex v₀ c fun p : Σ m, (Y m).V => (Y p.1).y p.2

variable {a v₀ c Y n k} in
theorem fiber_determined_by_base_coloring {x : ∀ v, Fin n → (fiber_construction_flat_instance_fiber_sigma a v₀ c Y).X v}
    (hx : (approximation_step_frobenius_approximation_convergence (fiber_construction_flat_instance_fiber_sigma a v₀ c Y) (.inl v₀) c n k).T x ≠ 0) (p : Σ m, (Y m).V) :
    x (.inr p) = fun i => c (x (.inl v₀) i) := by
  classical
  exact funext fun i => (ite_ne_right_iff.1 (prod_ne_zero_iff.1 (nonzero_T_implies_color_match_and_nonzero hx).2 i (mem_univ i))).1 p

variable {a v₀ c Y n k} in
theorem T_reduces_when_fiber_forced {x : ∀ v, Fin n → (fiber_construction_flat_instance_fiber_sigma a v₀ c Y).X v}
    (hx : ∀ p, x (.inr p) = fun i => c (x (.inl v₀) i)) :
    (approximation_step_frobenius_approximation_convergence (fiber_construction_flat_instance_fiber_sigma a v₀ c Y) (.inl v₀) c n k).T x = (approximation_step_frobenius_approximation_convergence a v₀ c n k).T fun v => x (.inl v) := by
  have h : power_2 n (fiber_construction_flat_instance_fiber_sigma a v₀ c Y).T x = power_2 n a.T fun v => x (.inl v) :=
    prod_congr rfl fun i _ => ite_eq_left fun p => congrFun (hx p) i
  dsimp only
  rw [h]
  rfl

theorem reduces_when_fiber_forced (x : ∀ v, Fin n → (fiber_construction_flat_instance_fiber_sigma a v₀ c Y).X v) :
    (approximation_step_frobenius_approximation_convergence (fiber_construction_flat_instance_fiber_sigma a v₀ c Y) (.inl v₀) c n k).step_integral x = (approximation_step_frobenius_approximation_convergence a v₀ c n k).step_integral fun v => x (.inl v) := by
  classical
  exact (pow_fiberwise_sum _ n x).trans ((sum_congr rfl fun i _ => extend_eval ..).trans (pow_fiberwise_sum a n _).symm)

theorem fiber_mul_product : (approximation_step_frobenius_approximation_convergence (a.extend_by_choice v₀ c Y) (.inl v₀) c n k).field_lifting_and_implicit_function
    ((approximation_step_frobenius_approximation_convergence (fiber_construction_flat_instance_fiber_sigma a v₀ c Y) (.inl v₀) c n k).mul (Sub_prod fun m => pow (Y m) (k m))) := by
  have key {z : ∀ v, Fin n → (a.extend_by_choice v₀ c Y).X v} {x : ∀ v, Fin n → (fiber_construction_flat_instance_fiber_sigma a v₀ c Y).X v}
      (hx : (approximation_step_frobenius_approximation_convergence (fiber_construction_flat_instance_fiber_sigma a v₀ c Y) (.inl v₀) c n k).T x ≠ 0) (e : x (.inl v₀) = z (.inl v₀))
      {p : Σ m, (Y m).V} {ξ : Fin (k p.1) → (Y p.1).X p.2} (hξ : ∃ h, supported_on_finset (support_pair (x (.inr p)) p.1) h (z (.inr p)) ξ) :
      ∃ h, supported_on_finset (support_pair (fun i => c (z (.inl v₀) i)) p.1) h (z (.inr p)) ξ := by
    rwa [fiber_determined_by_base_coloring hx, e] at hξ
  refine field_lifting_and_implicit_function.criterion ⟨(a.extend_by_choice v₀ c Y).V, (a.extend_by_choice v₀ c Y).y, id, Sum.elim id .inr, fun _ => rfl,
    Sum.rec (Sum.rec (fun _ => rfl) fun _ => rfl) fun _ => rfl,
    Sum.rec (fun v z x => x (.inl (.inl v)) = z (.inl v))
      fun p z x => ∃ h, supported_on_finset (support_pair (x (.inl (.inr p))) p.1) h (z (.inr p)) (x (.inr p)), ?_⟩
    (fun z x hx hA => ?_) (fun z x x' hx hx' hA hA' => ?_) fun z hz => ?_
  · rintro (v | p) z₁ z₂ x₁ x₂ h h'
    · exact congrArg₂ Eq (h' (.inl (.inl v)) rfl) (h _ rfl)
    · exact (congrArg₂ (fun η ξ => ∃ h, supported_on_finset (support_pair (x₁ (.inl (.inr p))) p.1) h η ξ) (h (.inr p) rfl)
        (h' (.inr p) rfl)).trans
        (congrArg (fun μ => ∃ h, supported_on_finset (support_pair μ p.1) h (z₂ (.inr p)) (x₂ (.inr p))) (h' (.inl (.inr p)) rfl))
  · have h0 := left_ne_zero_of_mul hx
    have e : (fun v => x (.inl (.inl v))) = fun v => z (.inl v) := funext fun v => hA (.inl v)
    have h : ∀ m, #(support_pair (fun i => c (z (.inl v₀) i)) m) = k m :=
      congrFun ((congrArg (complexity_card_filter c) (hA (.inl v₀))).symm.trans (nonzero_T_implies_color_match_and_nonzero h0).1)
    have hc := fun p => (key h0 (hA (.inl v₀)) (hA (.inr p))).2
    exact ⟨(T_multiplicative_under_expansion h hc).trans <| congrArg (· * _) <| Eq.symm <|
        (T_reduces_when_fiber_forced (fiber_determined_by_base_coloring h0)).trans (congrArg _ e),
      ((additive_under_expansion h hc).trans <| Eq.symm <| (mul_expectation ..).trans <| congrArg (· + _) <|
        (reduces_when_fiber_forced ..).trans (congrArg _ e)).le⟩
  · have e (v : a.V) : x (.inl (.inl v)) = x' (.inl (.inl v)) := (hA (.inl v)).trans (hA' (.inl v)).symm
    funext o
    rcases o with (v | p) | p
    · exact e v
    · exact (fiber_determined_by_base_coloring (left_ne_zero_of_mul hx) p).trans <| Eq.trans
        (congrArg (fun w i => c (w i)) (e v₀)) (fiber_determined_by_base_coloring (left_ne_zero_of_mul hx') p).symm
    · exact (key (left_ne_zero_of_mul hx) (hA (.inl v₀)) (hA (.inr p))).2.supported_on_finset_xi_unique
        (key (left_ne_zero_of_mul hx') (hA' (.inl v₀)) (hA' (.inr p))).2
  · obtain ⟨h, hp⟩ := pattern hz
    choose ξ hξ using fun p : Σ m, (Y m).V => supported_on_finset_exists_xi (h p.1) (hp p)
    let x : ∀ v, Fin n → (fiber_construction_flat_instance_fiber_sigma a v₀ c Y).X v := Sum.rec (fun v => z (.inl v)) fun _ i => c (z (.inl v₀) i)
    refine ⟨Sum.rec x ξ, fun h0 => hz ((T_multiplicative_under_expansion h hξ).trans (Eq.trans ?_ h0)), ?_⟩
    · exact congrArg (· * _) (T_reduces_when_fiber_forced (x := x) fun _ => rfl).symm
    · rintro (v | p)
      · exact rfl
      · exact ⟨_, hξ p⟩

variable {a Y} (ha : a.T ≠ 0) (hY : ∀ m, (Y m).T ≠ 0)
include hY

theorem fiber_pow_T_nonzero : (Sub_prod fun m => pow (Y m) (k m)).T ≠ 0 := sigma_nonzero_of_all_nonzero fun m => tensor_power_nonzero_in_good_family (hY m) _

theorem eval_pow_sum_eq_sum_mul_eval : (Sub_prod fun m => pow (Y m) (k m)).flat_energy F = ∑ m, k m * (Y m).flat_energy F :=
  (sigma_weighted_count_sum F _ fun m => tensor_power_nonzero_in_good_family (hY m) _).trans (sum_congr rfl fun m _ => pow_weighted_count_linear F (hY m) _)

include ha

theorem norm_nonzero : (a.extend_by_choice v₀ c Y).T ≠ 0 := by
  classical
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
  choose ξ hξ using fun m => Function.ne_iff.1 (hY m)
  refine Function.ne_iff.2 ⟨Sum.rec x fun p => if p.1 = c (x v₀) then some (ξ p.1 p.2) else none,
    _root_.mul_ne_zero hx ?_⟩
  exact (eval_composition_law (fun _ _ h => ite_eq_right h) fun _ => ite_eq_left rfl).trans_ne (hξ _)

theorem norm_composed_le_norm : (a.add_vertex_weight v₀ fun x => (Y (c x)).flat_energy F).flat_energy F ≤ (a.extend_by_choice v₀ c Y).flat_energy F := by
  refine bound_via_filtered_power F (a := a.add_vertex_weight v₀ fun x => (Y (c x)).flat_energy F) ha v₀ c fun n k h => ?_
  have h0 := mul_T_ne_zero (a := approximation_step_frobenius_approximation_convergence a v₀ c n k) h (fiber_pow_T_nonzero k hY)
  have hs := mul_expansion a v₀ c Y n k
  have h1 := (field_lifting_and_implicit_function.counting_at_N_bound F hs h0).trans (bound_by_n_times_base F _ _ _ (norm_nonzero v₀ c ha hY) (field_lifting_and_implicit_function.ne_zero_of_equiv hs h0))
  rw [weight_mul_additive F (a := approximation_step_frobenius_approximation_convergence a v₀ c n k) h (fiber_pow_T_nonzero k hY), eval_pow_sum_eq_sum_mul_eval F k hY] at h1
  exact (additive_under_color_weight F a v₀ c (fun m => (Y m).flat_energy F) h).trans_le h1

theorem norm_le_norm_restriction :
    (a.extend_by_choice v₀ c Y).flat_energy F ≤ ((fiber_construction_flat_instance_fiber_sigma a v₀ c Y).add_vertex_weight (.inl v₀) fun x => (Y (c x)).flat_energy F).flat_energy F := by
  have hB : (fiber_construction_flat_instance_fiber_sigma a v₀ c Y).T ≠ 0 := by
    classical
    exact field_lifting_and_implicit_function.ne_zero_of_equiv (construction_flat_instance_fiber_sigma ..) ha
  refine bound_via_filtered_power F (norm_nonzero v₀ c ha hY) (.inl v₀) c fun n k h => ?_
  have hs := fiber_mul_product a v₀ c Y n k
  have h0 : (approximation_step_frobenius_approximation_convergence (fiber_construction_flat_instance_fiber_sigma a v₀ c Y) (.inl v₀) c n k).T ≠ 0 := fun h0 =>
    field_lifting_and_implicit_function.ne_zero_of_equiv hs h (funext fun x => mul_eq_zero_of_left (congrFun h0 _) _)
  have h1 := field_lifting_and_implicit_function.counting_at_N_bound F hs h
  rw [weight_mul_additive F h0 (fiber_pow_T_nonzero k hY), eval_pow_sum_eq_sum_mul_eval F k hY] at h1
  exact (h1.trans_eq (additive_under_color_weight F _ _ _ (fun m => (Y m).flat_energy F) h0).symm).trans
    (bound_by_n_times_base F ((fiber_construction_flat_instance_fiber_sigma a v₀ c Y).add_vertex_weight (.inl v₀) fun x => (Y (c x)).flat_energy F) (.inl v₀) c hB h0)

omit ha hY in
theorem eval_composition_identity_flat_instance_fiber_sigma {Q : Type} [Fintype Q] [DecidableEq Q] (q : Q → euclidean_plane) (g : a.X v₀ → ℝ) :
    ((a.flat_glue_vertex v₀ c q).add_vertex_weight (.inl v₀) g).field_lifting_and_implicit_function ((a.add_vertex_weight v₀ g).flat_glue_vertex v₀ c q) :=
  field_lifting_and_implicit_function.via_predicate_support (a := (a.flat_glue_vertex v₀ c q).add_vertex_weight (.inl v₀) g) (b := (a.add_vertex_weight v₀ g).flat_glue_vertex v₀ c q) id (fun _ => rfl)
    (fun _ _ => True) (fun _ x => x) (fun _ _ => rfl) (fun _ _ _ => trivial) fun z _ =>
    ((eval_real_extension_additive ..).trans <| Eq.symm <| (extend_eval (a.add_vertex_weight v₀ g) v₀ c q z).trans <| (eval_real_extension_additive ..).trans <|
      congrArg (· + _) (extend_eval a v₀ c q z).symm).le

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_fiber_sigma
