module

public import Proofs.exponential_monotone_bounds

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

theorem t_is_supported_on_phi_image.enumeration_covers_set (h : t_is_supported_on_phi_image a μ φ) {x} (hx : a.T x ≠ 0) : ∃ s, x = φ s := by
  by_contra! kernel_nonzero_2
  exact hx <| (h x).trans <| sum_eq_zero fun s _ => ite_eq_right (kernel_nonzero_2 s)

theorem construction_symmetrized_configurations (hφ : Function.Injective φ) (h1 : ∀ s, a.T (φ s) = μ s)
    (h0 : ∀ x, a.T x ≠ 0 → ∃ s, x = φ s) : t_is_supported_on_phi_image a μ φ := by
  intro x
  by_cases hx : ∃ s, x = φ s
  · obtain ⟨s, rfl⟩ := hx
    rw [h1, sum_eq_single s (fun t _ ht => ite_eq_right fun e => ht (hφ e).symm) (by simp),
      ite_eq_left rfl]
  · rw [sum_eq_zero fun s _ => ite_eq_right fun e => hx ⟨s, e⟩]
    by_contra h2
    exact hx (h0 x h2)

theorem t_is_supported_on_phi_image.up (h : t_is_supported_on_phi_image a μ φ) (c : ℝ) : t_is_supported_on_phi_image (a.up c) μ φ :=
  h

theorem t_is_supported_on_phi_image.equiv_reindex {S' : Type} [Fintype S'] (h : t_is_supported_on_phi_image a μ φ) (e : S' ≃ S) :
    t_is_supported_on_phi_image a (μ ∘ e) (φ ∘ e) :=
  fun x => (h x).trans (e.sum_comp _).symm

theorem t_is_supported_on_phi_image.injective_reindex {S' : Type} [Fintype S'] (h : t_is_supported_on_phi_image a μ φ) {f : S' → S}
    (hf : Function.Injective f) (h0 : ∀ s ∉ Set.range f, μ s = 0) : t_is_supported_on_phi_image a (μ ∘ f) (φ ∘ f) :=
  fun x => (h x).trans
    (Fintype.sum_of_injective f hf _ _ (fun s hs => by simp [h0 s hs]) fun _ => rfl).symm

theorem t_is_supported_on_phi_image.empty_type_ex_zero [IsEmpty S] (h : t_is_supported_on_phi_image a μ φ) (F : Flat) (G : ℝ) : a.ex F G = 0 :=
  flat_instance_indexed_norm_entropy_fiber.ex_eq_zero_when_T_zero F G <| funext fun x => by simp [h x]

theorem valuation_of_shifted_locus (a : flat_instance_indexed_norm_entropy_fiber) (c : ℝ) (x) : (a.up c).step_integral x = a.step_integral x + c :=
  (add_assoc _ _ _).symm

open Classical in
def pairing_construction (a b : flat_instance_indexed_norm_entropy_fiber) (φ : S → ∀ v, a.X v) (ψ : S → ∀ v, b.X v) : pairing_structure ℚ a.X b.X a.y b.y where
  Z := (univ.image a.y ∪ univ.image b.y : Finset euclidean_plane)
  place z := z
  p v := ⟨a.y v, by simp⟩
  p' v := ⟨b.y v, by simp⟩
  hp _ := rfl
  hp' _ := rfl
  A z x x' := if ∃ s, (∀ v, a.y v = z → x v = φ s v) ∧ ∀ v, b.y v = z → x' v = ψ s v then 1 else 0
  loc z x₁ x₂ x₁' x₂' h h' := by
    refine if_congr (exists_congr fun s => and_congr ?_ ?_) rfl rfl
    · exact forall_congr' fun v => forall_congr' fun boolean_component_weight => by rw [h v (Subtype.ext boolean_component_weight)]
    · exact forall_congr' fun v => forall_congr' fun boolean_component_weight => by rw [h' v (Subtype.ext boolean_component_weight)]

theorem nonzero_A_implies_eq (hk : ∀ v, well_defined_on_phi_fibers b ψ (a.y v) fun s => φ s v) {x} {s : S}
    (h : ∀ z, (pairing_construction a b φ ψ).A z x (ψ s) ≠ 0) : x = φ s := by
  funext v
  have := h ((pairing_construction a b φ ψ).p v)
  simp only [pairing_construction, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at this
  obtain ⟨t, hx, hψ⟩ := this
  rw [hx v rfl]
  exact hk v t s fun u hu => (hψ u hu).symm

open Classical in
theorem product_A_orthogonality (hk : ∀ v, well_defined_on_phi_fibers b ψ (a.y v) fun s => φ s v) (x) (s : S) :
    ∏ z, (pairing_construction a b φ ψ).A z x (ψ s) = if x = φ s then 1 else 0 := by
  split_ifs with hxs
  · subst hxs
    exact prod_eq_one fun z _ => ite_eq_left ⟨s, fun _ _ => rfl, fun _ _ => rfl⟩
  · rw [prod_eq_zero_iff]
    by_contra! kernel_nonzero_2
    exact hxs (nonzero_A_implies_eq hk fun z => kernel_nonzero_2 z (mem_univ z))

theorem t_is_supported_on_phi_image.g_S_bound (ha : t_is_supported_on_phi_image a μ φ) (hb : t_is_supported_on_phi_image b μ ψ)
    (hk : ∀ v, well_defined_on_phi_fibers b ψ (a.y v) fun s => φ s v)
    (hw : ∀ s, a.step_integral (φ s) ≤ b.step_integral (ψ s)) : a.structure_dominance_transitive_closure b := by
  have hb' : ∀ x, b.T x = _ := hb
  refine flat_instance_indexed_norm_entropy_fiber.field_lifting_and_implicit_function.g_S_bound ⟨pairing_construction a b φ ψ, fun x => ?_, fun x x' hx' hA => ?_⟩
  · simp_rw [ha x, hb', mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_eq_single (ψ s) (fun x' _ hx' => by rw [ite_eq_right hx', mul_zero]) (by simp),
      ite_eq_left rfl, product_A_orthogonality hk]
    split_ifs <;> simp
  · obtain ⟨s, rfl⟩ := hb.enumeration_covers_set hx'
    rw [nonzero_A_implies_eq hk hA]
    exact hw s

theorem t_is_supported_on_phi_image.dominates_ex_le (ha : t_is_supported_on_phi_image a μ φ) (hb : t_is_supported_on_phi_image b μ ψ)
    (hk : ∀ v, well_defined_on_phi_fibers b ψ (a.y v) fun s => φ s v) {c : ℝ}
    (hw : ∀ s, a.step_integral (φ s) ≤ b.step_integral (ψ s) + c) (F : Flat) {G : ℝ} (hG : 0 < G) :
    a.ex F G ≤ Real.exp (c / G) * b.ex F G := by
  rw [← flat_instance_indexed_norm_entropy_fiber.ex_upper_equals_lift F b c]
  exact (ha.g_S_bound (hb.up c) hk fun s => (hw s).trans_eq (valuation_of_shifted_locus b c _).symm).dominates_ex_le F hG

def mul_X_def {S' : Type} (a b : flat_instance_indexed_norm_entropy_fiber) (φ : S → ∀ v, a.X v) (ψ : S' → ∀ v, b.X v) (s : S × S') :
    ∀ v, (a.mul b).X v :=
  Sum.rec (φ s.1) (ψ s.2)

theorem t_is_supported_on_phi_image.mul {S' : Type} [Fintype S'] {ν : S' → ℚ} {ψ : S' → ∀ v, b.X v} (ha : t_is_supported_on_phi_image a μ φ)
    (hb : t_is_supported_on_phi_image b ν ψ) : t_is_supported_on_phi_image (a.mul b) (fun s => μ s.1 * ν s.2) (mul_X_def a b φ ψ) := by
  intro x
  refine (congrArg₂ (· * ·) (ha _) (hb _)).trans ?_
  rw [sum_mul_sum, ← univ_product_univ, sum_product]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  have key : x = mul_X_def a b φ ψ (s, t) ↔
      (fun v => x (.inl v)) = φ s ∧ (fun v => x (.inr v)) = ψ t :=
    ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => funext <| Sum.rec (congrFun h1) (congrFun h2)⟩
  split_ifs <;> first | rfl | (exfalso; tauto) | simp

theorem satisfies_property_symmetrized_configurations {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (M : Type) [Fintype M]
    (y : V → euclidean_plane) :
    t_is_supported_on_phi_image (flat_instance_indexed_norm_entropy_fiber.stdBasis_x M y) (fun _ : M => 1) fun m _ => m := by
  refine construction_symmetrized_configurations (fun m m' h => congrFun h (Classical.arbitrary V))
    (fun m => ite_eq_left fun _ _ => rfl) fun x hx => ?_
  have : ∀ u v, x u = x v := by_contra fun h => hx (ite_eq_right h)
  exact ⟨x (Classical.arbitrary V), funext fun u => this _ _⟩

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

theorem ext_satisfies_property (approximation_step_frobenius_approximation_convergence : S → M) (q : Q → euclidean_plane) : t_is_supported_on_phi_image (ext a μ φ approximation_step_frobenius_approximation_convergence q) μ (ext_index_map a μ φ approximation_step_frobenius_approximation_convergence q) :=
  fun _ => rfl

theorem ext_eq (approximation_step_frobenius_approximation_convergence : S → M) (q : Q → euclidean_plane) (s : S) :
    (ext a μ φ approximation_step_frobenius_approximation_convergence q).step_integral (ext_index_map a μ φ approximation_step_frobenius_approximation_convergence q s) = a.step_integral (φ s) := by
  change ∑ v : a.V ⊕ Q, _ + a.kronecker_delta_index = _
  rw [Fintype.sum_sum_type]
  simp [flat_instance_indexed_norm_entropy_fiber.step_integral, ext, ext_index_map]

theorem well_defined_on_phi_fibers.ext {p : euclidean_plane} {N : Type} {l : S → N} (h : well_defined_on_phi_fibers a φ p l) (approximation_step_frobenius_approximation_convergence : S → M)
    (q : Q → euclidean_plane) :
    well_defined_on_phi_fibers (ext a μ φ approximation_step_frobenius_approximation_convergence q) (ext_index_map a μ φ approximation_step_frobenius_approximation_convergence q) p l :=
  fun s s' hs => h s s' fun v boolean_component_weight => hs (.inl v) boolean_component_weight

theorem ext_relation_at_q (approximation_step_frobenius_approximation_convergence : S → M) (q : Q → euclidean_plane) (p : Q) :
    well_defined_on_phi_fibers (ext a μ φ approximation_step_frobenius_approximation_convergence q) (ext_index_map a μ φ approximation_step_frobenius_approximation_convergence q) (q p) approximation_step_frobenius_approximation_convergence :=
  fun _ _ hs => hs (.inr p) rfl

omit [Fintype S] in
theorem kernel_holds_for_y (v : a.V) : well_defined_on_phi_fibers a φ (a.y v) fun s => φ s v :=
  fun _ _ hs => hs v rfl

omit [Fintype S] in
theorem well_defined_on_phi_fibers.mono {p : euclidean_plane} {N N' : Type} {l : S → N} {l' : S → N'} (h : well_defined_on_phi_fibers a φ p l)
    (hl : ∀ s s', l s = l s' → l' s = l' s') : well_defined_on_phi_fibers a φ p l' :=
  fun s s' hs => hl s s' (h s s' hs)

def extend_X_component (a : flat_instance_indexed_norm_entropy_fiber) (φ : S → ∀ v, a.X v) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → euclidean_plane) (s : S) :
    ∀ v, (a.tensor_X_extension v₀ c q).X v := Sum.rec (φ s) fun _ => c (φ s v₀)

theorem t_is_supported_on_phi_image.tensor_X_extension (h : t_is_supported_on_phi_image a μ φ) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → euclidean_plane) :
    t_is_supported_on_phi_image (a.tensor_X_extension v₀ c q) μ (extend_X_component a φ v₀ c q) := by
  classical
  intro z
  dsimp only [flat_instance_indexed_norm_entropy_fiber.tensor_X_extension]
  split_ifs with hz
  · refine (h _).trans <| sum_congr rfl fun s _ =>
      if_congr ⟨fun e => funext fun v => ?_, fun e => ?_⟩ rfl rfl
    · cases v with
      | inl v => exact congrFun e v
      | inr p => rw [hz p]; exact congrArg c (congrFun e v₀)
    · subst e
      rfl
  · refine (sum_eq_zero fun s _ => ite_eq_right ?_).symm
    rintro rfl
    exact hz fun _ => rfl

omit [Fintype S] in
theorem extend_of (v₀ : a.V) (c : a.X v₀ → M) (q : Q → euclidean_plane) (s : S) :
    (a.tensor_X_extension v₀ c q).step_integral (extend_X_component a φ v₀ c q s) = a.step_integral (φ s) := by
  change ∑ v : a.V ⊕ Q, _ + a.kronecker_delta_index = _
  rw [Fintype.sum_sum_type]
  simp [flat_instance_indexed_norm_entropy_fiber.step_integral, flat_instance_indexed_norm_entropy_fiber.tensor_X_extension, extend_X_component]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.symmetrized_configurations
