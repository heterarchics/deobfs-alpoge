import Mathlib
import Proofs.graded_analytic_functions

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.analytic_functions_and_graded_rings
open MvPolynomial Classical
open lie_adjugation_intertwining (modular_form_transforms filtration_pair)

section h_section_76
variable {D : data_bundle_almost_complex_lattice_automorphic}

theorem analytic_add_analytic_functions_and_graded_rings {f g : vec_2 D.n ℝ → ℂ} (hf : D.smooth_decay_condition f) (hg : D.smooth_decay_condition g) : D.smooth_decay_condition (f + g) := by
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ + ψ, hφ.add hψ, fun y hy => by simp [e y hy, e' y hy]⟩

theorem analytic_mul_analytic_functions_and_graded_rings {f g : vec_2 D.n ℝ → ℂ} (hf : D.smooth_decay_condition f) (hg : D.smooth_decay_condition g) : D.smooth_decay_condition (f * g) := by
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ * ψ, hφ.mul hψ, fun y hy => by simp [e y hy, e' y hy]⟩

theorem analytic_const_analytic_functions_and_graded_rings (c : ℂ) : D.smooth_decay_condition (fun _ => c) := ⟨fun _ => c, differentiableOn_const c, fun _ _ => rfl⟩

theorem analytic_eq_on {f g : vec_2 D.n ℝ → ℂ} (hf : D.smooth_decay_condition f) (h : Set.EqOn f g D.X) : D.smooth_decay_condition g := by
  obtain ⟨φ, hφ, e⟩ := hf
  exact ⟨φ, hφ, fun y hy => (h hy).symm.trans (e y hy)⟩

theorem mem_analytic_eq_on {f g : vec_2 D.n ℝ → ℂ} (hf : f ∈ D.tempered_analytic_functions) (h : Set.EqOn f g D.X) : g ∈ D.tempered_analytic_functions := by
  obtain ⟨h1, C, k, b⟩ := hf
  exact ⟨analytic_eq_on h1 h, C, k, fun y hy => by rw [← h hy]; exact b y hy⟩

theorem mem_analytic_const (c : ℂ) : (fun _ => c : vec_2 D.n ℝ → ℂ) ∈ D.tempered_analytic_functions :=
  ⟨analytic_const_analytic_functions_and_graded_rings c, ‖c‖, 0, fun y _ => by simp⟩

theorem mem_analytic_add {f g : vec_2 D.n ℝ → ℂ} (hf : f ∈ D.tempered_analytic_functions) (hg : g ∈ D.tempered_analytic_functions) : f + g ∈ D.tempered_analytic_functions := by
  obtain ⟨h1, C, k, b⟩ := hf
  obtain ⟨h2, C', k', b'⟩ := hg
  refine ⟨analytic_add_analytic_functions_and_graded_rings h1 h2, |C| + |C'|, k + k', fun y hy => ?_⟩
  have one : (1 : ℝ) ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
  have p1 : (1 + ‖y‖) ^ k ≤ (1 + ‖y‖) ^ (k + k') := pow_le_pow_right₀ one (by omega)
  have p2 : (1 + ‖y‖) ^ k' ≤ (1 + ‖y‖) ^ (k + k') := pow_le_pow_right₀ one (by omega)
  have q_bracket_bound : 0 ≤ (1 + ‖y‖) ^ k := by positivity
  have pm_identity : 0 ≤ (1 + ‖y‖) ^ k' := by positivity
  calc ‖(f + g) y‖ = ‖f y + g y‖ := rfl
    _ ≤ ‖f y‖ + ‖g y‖ := norm_add_le _ _
    _ ≤ C * (1 + ‖y‖) ^ k + C' * (1 + ‖y‖) ^ k' := add_le_add (b y hy) (b' y hy)
    _ ≤ |C| * (1 + ‖y‖) ^ (k + k') + |C'| * (1 + ‖y‖) ^ (k + k') :=
        add_le_add (mul_le_mul (le_abs_self C) p1 q_bracket_bound (abs_nonneg C)) (mul_le_mul (le_abs_self C') p2 pm_identity (abs_nonneg C'))
    _ = (|C| + |C'|) * (1 + ‖y‖) ^ (k + k') := by ring

theorem mem_analytic_mul {f g : vec_2 D.n ℝ → ℂ} (hf : f ∈ D.tempered_analytic_functions) (hg : g ∈ D.tempered_analytic_functions) : f * g ∈ D.tempered_analytic_functions := by
  obtain ⟨h1, C, k, b⟩ := hf
  obtain ⟨h2, C', k', b'⟩ := hg
  refine ⟨analytic_mul_analytic_functions_and_graded_rings h1 h2, |C| * |C'|, k + k', fun y hy => ?_⟩
  have q_bracket_bound : 0 ≤ (1 + ‖y‖) ^ k := by have := norm_nonneg y; positivity
  have pm_identity : 0 ≤ (1 + ‖y‖) ^ k' := by have := norm_nonneg y; positivity
  have c1 : 0 ≤ C * (1 + ‖y‖) ^ k := (norm_nonneg _).trans (b y hy)
  calc ‖(f * g) y‖ = ‖f y‖ * ‖g y‖ := by simp
    _ ≤ (C * (1 + ‖y‖) ^ k) * (C' * (1 + ‖y‖) ^ k') := mul_le_mul (b y hy) (b' y hy) (norm_nonneg _) c1
    _ ≤ (|C| * (1 + ‖y‖) ^ k) * (|C'| * (1 + ‖y‖) ^ k') :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) q_bracket_bound) (mul_le_mul_of_nonneg_right (le_abs_self C') pm_identity)
          ((norm_nonneg _).trans (b' y hy)) (by positivity)
    _ = |C| * |C'| * (1 + ‖y‖) ^ (k + k') := by ring

theorem mem_analytic_finsum {ι : Type} (s : Finset ι) (g : ι → vec_2 D.n ℝ → ℂ) (h : ∀ i, g i ∈ D.tempered_analytic_functions) :
    (fun y => ∑ i ∈ s, g i y) ∈ D.tempered_analytic_functions := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact mem_analytic_const 0
  | @insert a s ha ih =>
    have e : (fun y => ∑ i ∈ insert a s, g i y) = g a + fun y => ∑ i ∈ s, g i y := by
      funext y; simp [Finset.sum_insert ha]
    rw [e]; exact mem_analytic_add (h a) ih

variable (Γ : Subgroup (gl_int D.n))

theorem gev_const_zero (k : ℕ) : modular_form_transforms D Γ k 0 :=
  ⟨mem_analytic_const 0, fun _ _ _ _ => by simp⟩

theorem gev_const_one : modular_form_transforms D Γ 0 (fun _ => 1) := ⟨mem_analytic_const 1, fun _ _ _ _ => by simp⟩

theorem gev_add {k : ℕ} {f g : vec_2 D.n ℝ → ℂ} (hf : modular_form_transforms D Γ k f) (hg : modular_form_transforms D Γ k g) : modular_form_transforms D Γ k (f + g) :=
  ⟨mem_analytic_add hf.1 hg.1, fun γ hγ y hy => by simp [hf.2 γ hγ y hy, hg.2 γ hγ y hy, mul_add]⟩

theorem gev_smul {k : ℕ} (c : ℂ) {f : vec_2 D.n ℝ → ℂ} (hf : modular_form_transforms D Γ k f) : modular_form_transforms D Γ k (c • f) := by
  refine ⟨?_, fun γ hγ y hy => by rw [Pi.smul_apply, Pi.smul_apply, hf.2 γ hγ y hy, smul_eq_mul, smul_eq_mul]; ring⟩
  have : c • f = (fun _ => c) * f := by funext y; simp
  rw [this]; exact mem_analytic_mul (mem_analytic_const c) hf.1

theorem gev_mul {a b : ℕ} {f g : vec_2 D.n ℝ → ℂ} (hf : modular_form_transforms D Γ a f) (hg : modular_form_transforms D Γ b g) : modular_form_transforms D Γ (a + b) (f * g) :=
  ⟨mem_analytic_mul hf.1 hg.1, fun γ hγ y hy => by
    rw [Pi.mul_apply, Pi.mul_apply, hf.2 γ hγ y hy, hg.2 γ hγ y hy, pow_add]; ring⟩

theorem gev_subgroup {Γ' : Subgroup (gl_int D.n)} (hΓ : Γ' ≤ Γ) {k : ℕ} {f : vec_2 D.n ℝ → ℂ} (hf : modular_form_transforms D Γ k f) :
    modular_form_transforms D Γ' k f := ⟨hf.1, fun γ hγ => hf.2 γ (hΓ hγ)⟩

theorem diff_oper_eq_diff_oper_comp {M k : ℕ} {f : vec_2 D.n ℝ → ℂ} : D.symplectic_change_of_basis M k f ↔ modular_form_transforms D (D.tag_of M) k f := Iff.rfl

theorem group_action_one_analytic_functions_and_graded_rings (y : vec_2 D.n ℝ) : multiplicative_action_instance (1 : gl_int D.n) y = y := by
  simp [multiplicative_action_instance]

theorem group_action_mul_analytic_functions_and_graded_rings (a b : gl_int D.n) (y : vec_2 D.n ℝ) : multiplicative_action_instance (a * b) y = multiplicative_action_instance a (multiplicative_action_instance b y) := by
  simp only [multiplicative_action_instance, Units.val_mul]
  rw [Matrix.mulVec_mulVec]
  congr 1
  exact Matrix.map_mul (f := Int.castRingHom ℝ)

theorem group_action_preserves_domain_analytic_functions_and_graded_rings {M : ℕ} {γ : gl_int D.n} (h : γ ∈ D.tag_of M) : multiplicative_action_instance γ '' D.X = D.X := by
  unfold data_bundle_almost_complex_lattice_automorphic.tag_of at h
  induction h using Subgroup.closure_induction with
  | mem x hx => exact hx.1.2
  | one => ext y; simp [group_action_one_analytic_functions_and_graded_rings]
  | mul a b _ _ ha hb =>
    rw [show multiplicative_action_instance (a * b) = multiplicative_action_instance a ∘ multiplicative_action_instance b from funext (group_action_mul_analytic_functions_and_graded_rings a b), Set.image_comp, hb, ha]
  | inv a _ ha =>
    calc multiplicative_action_instance a⁻¹ '' D.X = multiplicative_action_instance a⁻¹ '' (multiplicative_action_instance a '' D.X) := by rw [ha]
      _ = D.X := by
        rw [Set.image_image]
        simp [← group_action_mul_analytic_functions_and_graded_rings, group_action_one_analytic_functions_and_graded_rings]

theorem group_action_maps_into_domain {M : ℕ} {γ : gl_int D.n} (h : γ ∈ D.tag_of M) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) : multiplicative_action_instance γ y ∈ D.X := by
  rw [← group_action_preserves_domain_analytic_functions_and_graded_rings h]; exact ⟨y, hy, rfl⟩

end h_section_76

section h_section_25
variable {D : data_bundle_almost_complex_lattice_automorphic} {M w : ℕ}

def extend_function_by_zero_analytic_functions_and_graded_rings (F : D.X × ℂ → ℂ) (t : ℂ) (y : vec_2 D.n ℝ) : ℂ := if h : y ∈ D.X then F (⟨y, h⟩, t) else 0

theorem eval_eq_extend_at_one (r : PerfectoidData D M w) : of_Over_pair r = extend_function_by_zero_analytic_functions_and_graded_rings r.1 1 := rfl

def is_finite_sum_of_polys (D : data_bundle_almost_complex_lattice_automorphic) (F : D.X × ℂ → ℂ) : Prop := ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℕ) (g : ι → vec_2 D.n ℝ → ℂ),
  (∀ i, g i ∈ D.tempered_analytic_functions) ∧ ∀ p, F p = ∑ i, p.2 ^ e i * g i p.1

theorem member_is_finite_sum {F : D.X × ℂ → ℂ} (hF : F ∈ PerfectoidData D M w) : is_finite_sum_of_polys D F := by
  unfold PerfectoidData at hF
  induction hF using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨k, f, hf, rfl⟩ := hx
    exact ⟨Unit, inferInstance, fun _ => k, fun _ => f, fun _ => hf.1, fun p => by simp [hat]⟩
  | algebraMap c =>
    exact ⟨Unit, inferInstance, fun _ => 0, fun _ _ => c, fun _ => mem_analytic_const c, fun p => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨ι, _, e, g, hg, hx⟩ := hx
    obtain ⟨ι', _, e', g', hg', hy⟩ := hy
    exact ⟨ι ⊕ ι', inferInstance, Sum.elim e e', Sum.elim g g', by rintro (i | i) <;> simp [hg, hg'],
      fun p => by simp [hx, hy, Fintype.sum_sum_type]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨ι, _, e, g, hg, hx⟩ := hx
    obtain ⟨ι', _, e', g', hg', hy⟩ := hy
    refine ⟨ι × ι', inferInstance, fun q => e q.1 + e' q.2, fun q => g q.1 * g' q.2,
      fun q => mem_analytic_mul (hg _) (hg' _), fun p => ?_⟩
    rw [Pi.mul_apply, hx, hy, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.mul_apply, pow_add]; ring

theorem slice_of_finite_sum_in_class {F : D.X × ℂ → ℂ} (h : is_finite_sum_of_polys D F) (t : ℂ) : extend_function_by_zero_analytic_functions_and_graded_rings F t ∈ D.tempered_analytic_functions := by
  obtain ⟨ι, _, e, g, hg, hF⟩ := h
  have hs : (fun y => ∑ i ∈ Finset.univ, (fun i y => t ^ e i * g i y) i y) ∈ D.tempered_analytic_functions :=
    mem_analytic_finsum _ _ fun i => (mem_analytic_mul (mem_analytic_const (t ^ e i)) (hg i) :)
  exact mem_analytic_eq_on hs fun y hy => by simp [extend_function_by_zero_analytic_functions_and_graded_rings, hy, hF]

theorem identity_thm_finite_sum {F : D.X × ℂ → ℂ} (h : is_finite_sum_of_polys D F) (A : Set ℂ) (hA : A.Infinite)
    (hz : ∀ t ∈ A, ∀ y, F (y, t) = 0) : F = 0 := by
  obtain ⟨ι, _, e, g, hg, hF⟩ := h
  funext p
  let P : Polynomial ℂ := ∑ i, Polynomial.C (g i p.1) * Polynomial.X ^ e i
  have ev : ∀ t, P.eval t = F (p.1, t) := fun t => by
    rw [hF]
    simp only [P, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have P0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P (hA.mono fun t ht => by
    show P.IsRoot t
    rw [Polynomial.IsRoot.def, ev]; exact hz t ht p.1)
  have e2 := ev p.2
  rw [P0, Polynomial.eval_zero] at e2
  simpa using e2.symm

theorem ring_is_domain_analytic_functions_and_graded_rings (hI : D.irreducible_set_property D.X) : IsDomain (PerfectoidData D M w) := by
  have hy0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  haveI : Nontrivial (PerfectoidData D M w) := ⟨⟨0, 1, fun h => by
    have := congrArg (fun r : PerfectoidData D M w => r.1 (⟨D.y₀, hy0⟩, 0)) h
    simp at this⟩⟩
  haveI : NoZeroDivisors (PerfectoidData D M w) := ⟨fun {a b} hab => by
    have ha := member_is_finite_sum a.2
    have hb := member_is_finite_sum b.2
    have key : ∀ t : ℂ, (∀ y : D.X, a.1 (y, t) = 0) ∨ ∀ y : D.X, b.1 (y, t) = 0 := fun t => by
      have hh := hI _ _ (slice_of_finite_sum_in_class ha t).1 (slice_of_finite_sum_in_class hb t).1 (fun y hy => by
        have := congrArg (fun r : PerfectoidData D M w => r.1 (⟨y, hy⟩, t)) hab
        simpa [extend_function_by_zero_analytic_functions_and_graded_rings, hy] using this)
      rcases hh with h | h
      · exact Or.inl fun y => by simpa [extend_function_by_zero_analytic_functions_and_graded_rings, y.2] using h y.1 y.2
      · exact Or.inr fun y => by simpa [extend_function_by_zero_analytic_functions_and_graded_rings, y.2] using h y.1 y.2
    have hu : {t : ℂ | ∀ y : D.X, a.1 (y, t) = 0} ∪ {t | ∀ y : D.X, b.1 (y, t) = 0} = Set.univ :=
      Set.eq_univ_of_forall key
    have hinf : ({t : ℂ | ∀ y : D.X, a.1 (y, t) = 0} ∪ {t | ∀ y : D.X, b.1 (y, t) = 0}).Infinite := by
      rw [hu]; exact Set.infinite_univ
    rcases Set.infinite_union.1 hinf with h | h
    · exact Or.inl (Subtype.ext ((identity_thm_finite_sum ha _ h fun t ht y => ht y).trans (ZeroMemClass.coe_zero _).symm))
    · exact Or.inr (Subtype.ext ((identity_thm_finite_sum hb _ h fun t ht y => ht y).trans (ZeroMemClass.coe_zero _).symm))⟩
  exact NoZeroDivisors.to_isDomain _

theorem top_maps_to_top_analytic_functions_and_graded_rings (n : ℕ) : real_span_lie (⊤ : nat_le_mul_class n) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [pi_eq_sum_univ v]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨fun j => if i = j then 1 else 0, Submodule.mem_top, ?_⟩)
  funext j; simp only [int_to_rat_coe]; split_ifs <;> simp

theorem field_implies_domain_property (h5 : F.gram_matrix_determinant) (D : data_bundle_almost_complex_lattice_automorphic) : D.irreducible_set_property D.X := by
  have hy0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have top_divides_y0 : D.compatible_tau_lie ⊤ D.y₀ := ⟨hy0, fun _ _ _ _ => Submodule.mem_top, fun _ _ => by
    rw [top_maps_to_top_analytic_functions_and_graded_rings]; exact Submodule.mem_top⟩
  have h := (h5 D ⊤ D.y₀ top_divides_y0).2.2.2.2.2.2.2.1
  have ws : D.shifted_set ⊤ D.y₀ = D.X := by
    ext y; simp [data_bundle_almost_complex_lattice_automorphic.shifted_set, top_maps_to_top_analytic_functions_and_graded_rings]
  rwa [ws] at h

theorem mem_filtered_subring_iff {Γ : Subgroup (gl_int D.n)} {k : ℕ} {r : PerfectoidData D M w} :
    r ∈ upper_triangle_function M w Γ k ↔ ∃ f, modular_form_transforms D Γ (w * k) f ∧ r.1 = hat D k f := by
  constructor
  · intro h
    unfold upper_triangle_function at h
    induction h using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact ⟨0, gev_const_zero Γ _, by funext p; simp [hat]⟩
    | add x y _ _ hx hy =>
      obtain ⟨f, hf, ex⟩ := hx
      obtain ⟨g, hg, eval_mv_poly_map⟩ := hy
      exact ⟨f + g, gev_add Γ hf hg, by funext p; simp [ex, eval_mv_poly_map, hat, mul_add]⟩
    | smul c x _ hx =>
      obtain ⟨f, hf, ex⟩ := hx
      exact ⟨c • f, gev_smul Γ c hf, by funext p; simp [ex, hat]; try ring⟩
  · intro h; exact Submodule.subset_span h

theorem filtered_subring_mul {Γ : Subgroup (gl_int D.n)} {j k : ℕ} {a b : PerfectoidData D M w} (ha : a ∈ upper_triangle_function M w Γ j)
    (hb : b ∈ upper_triangle_function M w Γ k) : a * b ∈ upper_triangle_function M w Γ (j + k) := by
  obtain ⟨f, hf, idempotent_commutes_with_a⟩ := mem_filtered_subring_iff.1 ha
  obtain ⟨g, hg, prime_bound⟩ := mem_filtered_subring_iff.1 hb
  refine mem_filtered_subring_iff.2 ⟨f * g, by rw [mul_add]; exact gev_mul Γ hf hg, ?_⟩
  funext p; simp [idempotent_commutes_with_a, prime_bound, hat, pow_add]; try ring

theorem one_mem_graded_component_zero (Γ : Subgroup (gl_int D.n)) : (1 : PerfectoidData D M w) ∈ upper_triangle_function M w Γ 0 :=
  mem_filtered_subring_iff.2 ⟨fun _ => 1, by rw [mul_zero]; exact gev_const_one Γ, by funext p; simp [hat]⟩

theorem hat_mem_graded_module {k : ℕ} {f : vec_2 D.n ℝ → ℂ} (hf : D.symplectic_change_of_basis M (w * k) f) : hat D k f ∈ PerfectoidData D M w :=
  Algebra.subset_adjoin ⟨k, f, hf, rfl⟩

theorem sup_graded_components_is_top : ⨆ k, upper_triangle_function M w (D.tag_of M) k = ⊤ := by
  have mul : ∀ a b : PerfectoidData D M w, a ∈ ⨆ k, upper_triangle_function M w (D.tag_of M) k → b ∈ ⨆ k, upper_triangle_function M w (D.tag_of M) k →
      a * b ∈ ⨆ k, upper_triangle_function M w (D.tag_of M) k := by
    intro a b ha hb
    rw [Submodule.iSup_eq_span] at ha hb ⊢
    induction ha using Submodule.span_induction with
    | mem x hx =>
      induction hb using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hx
        obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hy
        exact Submodule.subset_span (Set.mem_iUnion.2 ⟨j + k, filtered_subring_mul hj hk⟩)
      | zero => rw [mul_zero]; exact zero_mem _
      | add y y' _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
      | smul c y _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
    | zero => rw [zero_mul]; exact zero_mem _
    | add x x' _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
    | smul c x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h
  have key : ∀ (F : D.X × ℂ → ℂ) (hF : F ∈ PerfectoidData D M w), (⟨F, hF⟩ : PerfectoidData D M w) ∈ ⨆ k, upper_triangle_function M w (D.tag_of M) k := by
    intro F hF
    unfold PerfectoidData at hF
    induction hF using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨k, f, hf, rfl⟩ := hx
      exact Submodule.mem_iSup_of_mem k (mem_filtered_subring_iff.2 ⟨f, hf, rfl⟩)
    | algebraMap c =>
      convert Submodule.smul_mem (⨆ k, upper_triangle_function M w (D.tag_of M) k) c
        (Submodule.mem_iSup_of_mem 0 (one_mem_graded_component_zero (M := M) (w := w) (D.tag_of M))) using 1
      apply Subtype.ext; funext p; simp [Algebra.algebraMap_eq_smul_one]
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul _ _ hx hy
  rw [eq_top_iff]
  rintro ⟨F, hF⟩ -
  exact key F hF

theorem graded_components_independent_analytic_functions_and_graded_rings {Γ : Subgroup (gl_int D.n)} (s : Finset ℕ) (v : ℕ → PerfectoidData D M w) (boolean_component_weight : ∀ k, v k ∈ upper_triangle_function M w Γ k)
    (h0 : ∑ k ∈ s, v k = 0) : ∀ k ∈ s, v k = 0 := by
  choose f hf eval_shifted using fun k => mem_filtered_subring_iff.1 (boolean_component_weight k)
  intro k hk
  apply Subtype.ext
  rw [eval_shifted k, ZeroMemClass.coe_zero]
  funext p
  have hp : ∀ t : ℂ, ∑ j ∈ s, t ^ j * f j p.1 = 0 := fun t => by
    have := congrArg (fun r : PerfectoidData D M w => r.1 (p.1, t)) h0
    simpa [eval_shifted, hat, Finset.sum_apply] using this
  let P : Polynomial ℂ := ∑ j ∈ s, Polynomial.C (f j p.1) * Polynomial.X ^ j
  have P0 : P = 0 := Polynomial.funext fun t => by
    simp only [P, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_zero]
    rw [← hp t]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hc := congrArg (fun Q : Polynomial ℂ => Q.coeff k) P0
  simp [P, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, hk] at hc
  simp [hat, hc]

theorem mem_graded_component_iff_hat {Γ : Subgroup (gl_int D.n)} (hΓ : Γ ≤ D.tag_of 3) (k : ℕ) (r : PerfectoidData D M w) :
    r ∈ upper_triangle_function M w Γ k ↔ modular_form_transforms D Γ (w * k) (of_Over_pair r) ∧ r.1 = hat D k (of_Over_pair r) := by
  constructor
  · intro h
    obtain ⟨f, hf, e⟩ := mem_filtered_subring_iff.1 h
    have algebraic_extension_formally_etale : ∀ y ∈ D.X, of_Over_pair r y = f y := fun y hy => by simp [of_Over_pair, hy, e, hat]
    refine ⟨⟨mem_analytic_eq_on hf.1 fun y hy => (algebraic_extension_formally_etale y hy).symm, fun γ hγ y hy => ?_⟩, ?_⟩
    · rw [algebraic_extension_formally_etale _ (group_action_maps_into_domain (hΓ hγ) hy), algebraic_extension_formally_etale y hy, hf.2 γ hγ y hy]
    · rw [e]; funext p; simp [hat, algebraic_extension_formally_etale p.1 p.1.2]
  · rintro ⟨h1, h2⟩; exact mem_filtered_subring_iff.2 ⟨of_Over_pair r, h1, h2⟩

end h_section_25

theorem trivial_implication_placeholder (h5 : F.gram_matrix_determinant) : algebraic_properties := fun D M w =>
  ⟨ring_is_domain_analytic_functions_and_graded_rings (field_implies_domain_property h5 D), fun r => slice_of_finite_sum_in_class (member_is_finite_sum r.2) 1, sup_graded_components_is_top, fun s v boolean_component_weight h0 => graded_components_independent_analytic_functions_and_graded_rings s v boolean_component_weight h0,
    fun Γ hΓ k r => mem_graded_component_iff_hat hΓ k r⟩

end almost_complex_lattice_automorphic.analytic_functions_and_graded_rings
