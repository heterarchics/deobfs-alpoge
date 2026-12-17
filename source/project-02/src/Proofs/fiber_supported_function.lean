module

public import Proofs.flat_energy_exponential

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.symmetrized_configurations
open Flat (eval_subst_valuation)

variable {S : Type} [Fintype S] {μ : S → ℚ} {a b : flat_instance_indexed_norm_entropy_fiber} {φ : S → ∀ v, a.X v} {ψ : S → ∀ v, b.X v}

def t_is_supported_on_phi_image (a : flat_instance_indexed_norm_entropy_fiber) (μ : S → ℚ) (φ : S → ∀ v, a.X v) : Prop :=
  ∀ x, a.T x = ∑ s, haveI := Classical.propDecidable (x = φ s); if x = φ s then μ s else 0

def well_defined_on_phi_fibers (a : flat_instance_indexed_norm_entropy_fiber) (φ : S → ∀ v, a.X v) (p : euclidean_plane) {M : Type} (approximation_step_frobenius_approximation_convergence : S → M) : Prop :=
  ∀ s s', (∀ v, a.y v = p → φ s v = φ s' v) → approximation_step_frobenius_approximation_convergence s = approximation_step_frobenius_approximation_convergence s'

theorem t_is_supported_on_phi_image.fiber_function_constant (h : t_is_supported_on_phi_image a μ φ) {x} (hx : a.T x ≠ 0) : ∃ s, x = φ s := by
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  exact hx (by rw [h x]; exact sum_eq_zero fun s _ => ite_eq_right (kernel_nonzero s))

theorem t_is_supported_on_phi_image_iff (hφ : Function.Injective φ) (h1 : ∀ s, a.T (φ s) = μ s)
    (h0 : ∀ x, a.T x ≠ 0 → ∃ s, x = φ s) : t_is_supported_on_phi_image a μ φ := fun x => by
  by_cases hx : ∃ s, x = φ s
  · obtain ⟨s, rfl⟩ := hx
    rw [sum_eq_single s (fun s' _ kernel_nonzero => ite_eq_right fun h => kernel_nonzero (hφ h).symm) (by simp), ite_eq_left rfl, h1]
  · rw [sum_eq_zero fun s _ => ite_eq_right fun h => hx ⟨s, h⟩]
    exact not_not.1 fun h => hx (h0 x h)

theorem t_is_supported_on_phi_image.up (h : t_is_supported_on_phi_image a μ φ) (c : ℝ) : t_is_supported_on_phi_image (a.up c) μ φ := h

theorem t_is_supported_on_phi_image.tsum_sigma_equiv_reindex {S' : Type} [Fintype S'] (h : t_is_supported_on_phi_image a μ φ) (e : S' ≃ S) : t_is_supported_on_phi_image a (μ ∘ e) (φ ∘ e) := fun x => by
  classical
  rw [h x, ← e.sum_comp]
  rfl

theorem t_is_supported_on_phi_image.restrict_embedding_to_smaller_subalgebra {S' : Type} [Fintype S'] (h : t_is_supported_on_phi_image a μ φ) {f : S' → S} (hf : Function.Injective f)
    (h0 : ∀ s ∉ Set.range f, μ s = 0) : t_is_supported_on_phi_image a (μ ∘ f) (φ ∘ f) := fun x =>
  (h x).trans (Fintype.sum_of_injective f hf _ _ (fun s hs => by rw [h0 s hs, ite_self]) fun _ => rfl).symm

theorem t_is_supported_on_phi_image.ex_zero_on_empty [IsEmpty S] (h : t_is_supported_on_phi_image a μ φ) (F : Flat) (G : ℝ) : a.ex F G = 0 := by
  have : a.T = 0 := funext fun x => by rw [h x]; simp
  simp [flat_instance_indexed_norm_entropy_fiber.ex, this]

theorem up_adds_constant (a : flat_instance_indexed_norm_entropy_fiber) (c : ℝ) (x) : (a.up c).step_integral x = a.step_integral x + c :=
  (add_assoc _ _ _).symm

open Classical in
def pairing_construction (a b : flat_instance_indexed_norm_entropy_fiber) (φ : S → ∀ v, a.X v) (ψ : S → ∀ v, b.X v) : local_coupling ℚ a.X b.X a.y b.y where
  Z := (univ.image a.y ∪ univ.image b.y : Finset euclidean_plane)
  place z := z
  p v := ⟨a.y v, by simp⟩
  p' v := ⟨b.y v, by simp⟩
  hp _ := rfl
  hp' _ := rfl
  A z x x' := if ∃ s, (∀ v, a.y v = z → x v = φ s v) ∧ ∀ v, b.y v = z → x' v = ψ s v then 1 else 0
  loc z x₁ x₂ x₁' x₂' h h' := by
    refine if_congr (exists_congr fun s => and_congr ?_ ?_) rfl rfl
    · exact forall_congr' fun v => forall_congr' fun frame_derivative_formula => by rw [h v (Subtype.ext frame_derivative_formula)]
    · exact forall_congr' fun v => forall_congr' fun frame_derivative_formula => by rw [h' v (Subtype.ext frame_derivative_formula)]

theorem pairing_A_nonzero_implies_match (hk : ∀ v, well_defined_on_phi_fibers b ψ (a.y v) fun s => φ s v) {x} {s : S}
    (h : ∀ z, (pairing_construction a b φ ψ).A z x (ψ s) ≠ 0) : x = φ s := by
  funext v
  have hz := h ((pairing_construction a b φ ψ).p v)
  simp only [pairing_construction, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hz
  obtain ⟨s', h1, h2⟩ := hz
  exact (h1 v rfl).trans (hk v s' s fun u hu => (h2 u hu).symm)

open Classical in
theorem pairing_A_product_is_orthogonality (hk : ∀ v, well_defined_on_phi_fibers b ψ (a.y v) fun s => φ s v) (x) (s : S) :
    ∏ z, (pairing_construction a b φ ψ).A z x (ψ s) = if x = φ s then 1 else 0 := by
  split_ifs with hx
  · exact prod_eq_one fun z _ => ite_eq_left ⟨s, fun v _ => congrFun hx v, fun _ _ => rfl⟩
  · by_contra kernel_nonzero
    exact hx (pairing_A_nonzero_implies_match hk fun z => prod_ne_zero_iff.1 kernel_nonzero z (mem_univ z))

theorem t_is_supported_on_phi_image.mapped_sub (ha : t_is_supported_on_phi_image a μ φ) (hb : t_is_supported_on_phi_image b μ ψ) (hk : ∀ v, well_defined_on_phi_fibers b ψ (a.y v) fun s => φ s v)
    (hw : ∀ s, a.step_integral (φ s) ≤ b.step_integral (ψ s)) : a.structure_dominance_transitive_closure b := by
  classical
  refine flat_instance_indexed_norm_entropy_fiber.matrix_reduction_step.mapped_sub ⟨pairing_construction a b φ ψ, fun x => ?_, fun x x' hx' hA => ?_⟩
  · simp only [hb _, mul_sum]
    rw [ha x, sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_eq_single (ψ s) (fun x' _ kernel_nonzero => by rw [ite_eq_right kernel_nonzero, mul_zero]) (by simp), pairing_A_product_is_orthogonality hk,
      ite_eq_left rfl, ite_mul, one_mul, zero_mul]
    congr
  · obtain ⟨s, rfl⟩ := hb.fiber_function_constant hx'
    rw [pairing_A_nonzero_implies_match hk hA]
    exact hw s

theorem t_is_supported_on_phi_image.ex_upper_bound_probabilistic_independence_bounds_2 (ha : t_is_supported_on_phi_image a μ φ) (hb : t_is_supported_on_phi_image b μ ψ) (hk : ∀ v, well_defined_on_phi_fibers b ψ (a.y v) fun s => φ s v) {c : ℝ}
    (hw : ∀ s, a.step_integral (φ s) ≤ b.step_integral (ψ s) + c) (F : Flat) {G : ℝ} (hG : 0 < G) :
    a.ex F G ≤ Real.exp (c / G) * b.ex F G := by
  rw [← flat_instance_indexed_norm_entropy_fiber.ex_shift_by_up]
  exact (ha.mapped_sub (hb.up c) hk fun s => (hw s).trans_eq (up_adds_constant b c _).symm).ex_upper_bound_probabilistic_independence_bounds_2 F hG

def mul_index_map {S' : Type} (a b : flat_instance_indexed_norm_entropy_fiber) (φ : S → ∀ v, a.X v) (ψ : S' → ∀ v, b.X v) (s : S × S') : ∀ v, (a.mul b).X v :=
  Sum.rec (φ s.1) (ψ s.2)

theorem t_is_supported_on_phi_image.mul {S' : Type} [Fintype S'] {ν : S' → ℚ} {ψ : S' → ∀ v, b.X v} (ha : t_is_supported_on_phi_image a μ φ)
    (hb : t_is_supported_on_phi_image b ν ψ) : t_is_supported_on_phi_image (a.mul b) (fun s => μ s.1 * ν s.2) (mul_index_map a b φ ψ) := fun x => by
  refine (congrArg₂ (· * ·) (ha _) (hb _)).trans ?_
  rw [sum_mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => sum_congr rfl fun s' _ => ?_
  by_cases h : x = mul_index_map a b φ ψ (s, s')
  · subst h
    exact (congrArg₂ (· * ·) (ite_eq_left rfl) (ite_eq_left rfl)).trans (ite_eq_left rfl).symm
  · rw [ite_eq_right h]
    by_contra kernel_nonzero
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 kernel_nonzero
    refine h (funext ?_)
    rintro (v | v)
    exacts [congrFun (not_not.1 fun h => h1 (ite_eq_right h)) v, congrFun (not_not.1 fun h => h2 (ite_eq_right h)) v]

theorem constant_predicate_on_finite_type {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (M : Type) [Fintype M] (y : V → euclidean_plane) :
    t_is_supported_on_phi_image (flat_instance_indexed_norm_entropy_fiber.stdBasis_x M y) (fun _ : M => 1) fun m _ => m := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine t_is_supported_on_phi_image_iff (fun _ _ h => congrFun h v₀) (fun _ => ite_eq_left fun _ _ => rfl) fun x hx => ?_
  refine ⟨x v₀, funext fun v => ?_⟩
  by_contra kernel_nonzero
  exact hx (ite_eq_right fun h => kernel_nonzero (h v v₀))

variable {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q]

open Classical in
def ext (a : flat_instance_indexed_norm_entropy_fiber) (μ : S → ℚ) (φ : S → ∀ v, a.X v) (approximation_step_frobenius_approximation_convergence : S → M) (q : Q → euclidean_plane) : flat_instance_indexed_norm_entropy_fiber where
  V := a.V ⊕ Q
  X := Sum.rec a.X fun _ => M
  mul_fintype := Sum.rec a.mul_fintype fun _ => inferInstance
  T x := ∑ s, haveI := Classical.propDecidable (x = Sum.rec (φ s) fun _ => approximation_step_frobenius_approximation_convergence s)
    if x = Sum.rec (φ s) (fun _ => approximation_step_frobenius_approximation_convergence s) then μ s else 0
  y := Sum.elim a.y q
  wt := Sum.rec a.wt fun _ _ => 0
  kronecker_delta_index := a.kronecker_delta_index

def ext_index_map (a : flat_instance_indexed_norm_entropy_fiber) (μ : S → ℚ) (φ : S → ∀ v, a.X v) (approximation_step_frobenius_approximation_convergence : S → M) (q : Q → euclidean_plane) (s : S) :
    ∀ v, (ext a μ φ approximation_step_frobenius_approximation_convergence q).X v := Sum.rec (φ s) fun _ => approximation_step_frobenius_approximation_convergence s

theorem ext_satisfies_predicate (approximation_step_frobenius_approximation_convergence : S → M) (q : Q → euclidean_plane) : t_is_supported_on_phi_image (ext a μ φ approximation_step_frobenius_approximation_convergence q) μ (ext_index_map a μ φ approximation_step_frobenius_approximation_convergence q) := fun _ => rfl

theorem ext_eval (approximation_step_frobenius_approximation_convergence : S → M) (q : Q → euclidean_plane) (s : S) :
    (ext a μ φ approximation_step_frobenius_approximation_convergence q).step_integral (ext_index_map a μ φ approximation_step_frobenius_approximation_convergence q s) = a.step_integral (φ s) :=
  congrArg (· + a.kronecker_delta_index) <| (Fintype.sum_sum_type _).trans <| (congrArg (_ + ·) sum_const_zero).trans (add_zero _)

theorem well_defined_on_phi_fibers.ext {p : euclidean_plane} {N : Type} {l : S → N} (h : well_defined_on_phi_fibers a φ p l) (approximation_step_frobenius_approximation_convergence : S → M) (q : Q → euclidean_plane) :
    well_defined_on_phi_fibers (ext a μ φ approximation_step_frobenius_approximation_convergence q) (ext_index_map a μ φ approximation_step_frobenius_approximation_convergence q) p l :=
  fun s s' hs => h s s' fun v frame_derivative_formula => hs (.inl v) frame_derivative_formula

theorem ext_relation_at_q (approximation_step_frobenius_approximation_convergence : S → M) (q : Q → euclidean_plane) (p : Q) :
    well_defined_on_phi_fibers (ext a μ φ approximation_step_frobenius_approximation_convergence q) (ext_index_map a μ φ approximation_step_frobenius_approximation_convergence q) (q p) approximation_step_frobenius_approximation_convergence :=
  fun _ _ hs => hs (.inr p) rfl

omit [Fintype S] in
theorem y_satisfies_relation (v : a.V) : well_defined_on_phi_fibers a φ (a.y v) fun s => φ s v := fun _ _ hs => hs v rfl

omit [Fintype S] in
theorem well_defined_on_phi_fibers.mono {p : euclidean_plane} {N N' : Type} {l : S → N} {l' : S → N'} (h : well_defined_on_phi_fibers a φ p l)
    (hl : ∀ s s', l s = l s' → l' s = l' s') : well_defined_on_phi_fibers a φ p l' := fun s s' hs => hl s s' (h s s' hs)

def extend_X_component (a : flat_instance_indexed_norm_entropy_fiber) (φ : S → ∀ v, a.X v) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → euclidean_plane) (s : S) :
    ∀ v, (a.flat_glue_vertex v₀ c q).X v := Sum.rec (φ s) fun _ => c (φ s v₀)

theorem t_is_supported_on_phi_image.flat_glue_vertex (h : t_is_supported_on_phi_image a μ φ) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → euclidean_plane) :
    t_is_supported_on_phi_image (a.flat_glue_vertex v₀ c q) μ (extend_X_component a φ v₀ c q) := fun x => by
  classical
  simp only [flat_instance_indexed_norm_entropy_fiber.flat_glue_vertex]
  split_ifs with hx
  · refine (h _).trans <| sum_congr rfl fun s _ => if_congr ⟨fun h => funext ?_, fun h => ?_⟩ rfl rfl
    · rintro (v | p)
      exacts [congrFun h v, (hx p).trans (congrArg c (congrFun h v₀))]
    · subst h
      rfl
  · exact (sum_eq_zero fun s _ => ite_eq_right fun h => hx (by subst h; exact fun _ => rfl)).symm

omit [Fintype S] in
theorem extend_eval (v₀ : a.V) (c : a.X v₀ → M) (q : Q → euclidean_plane) (s : S) :
    (a.flat_glue_vertex v₀ c q).step_integral (extend_X_component a φ v₀ c q s) = a.step_integral (φ s) :=
  congrArg (· + a.kronecker_delta_index) <| (Fintype.sum_sum_type _).trans <| (congrArg (_ + ·) sum_const_zero).trans (add_zero _)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.symmetrized_configurations
