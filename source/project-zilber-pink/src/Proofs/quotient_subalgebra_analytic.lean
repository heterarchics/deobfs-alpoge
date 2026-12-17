import Proofs.automorphic_transfer_framework
import Proofs.adjoint_trace_form
import Proofs.separation_minimal_condition

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.Sc
section
open Set Filter Topology almost_complex_lattice_automorphic almost_complex_lattice_automorphic.group_action_analytic_solution
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Ω : Set E} (o : IsOpen Ω) (c : IsPreconnected Ω)
include o c
theorem iterate_R_ge_two {f g : E → ℂ} (a : AnalyticOnNhd ℂ f Ω) (b : AnalyticOnNhd ℂ g Ω) (x : ∃ v ∈ Ω, f v ≠ 0) (y : ∃ v ∈ Ω, g v ≠ 0) :
    ∃ v ∈ Ω, f v * g v ≠ 0 := by
  obtain ⟨v, m, x⟩ := x
  obtain ⟨w, m', y⟩ := y
  by_contra n
  exact y (b.eqOn_zero_of_preconnected_of_eventuallyEq_zero c m (((o.eventually_mem m).and
    ((a v m).continuousAt.eventually_ne x)).mono fun u t => by_contra fun z => n ⟨u, t.1, mul_ne_zero t.2 z⟩) m')
theorem cone_module_from_family {ι : Type} (s : Finset ι) {f : ι → E → ℂ} (ne : Ω.Nonempty) (a : ∀ i ∈ s, AnalyticOnNhd ℂ (f i) Ω)
    (x : ∀ i ∈ s, ∃ v ∈ Ω, f i v ≠ 0) : ∃ v ∈ Ω, ∏ i ∈ s, f i v ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ne.imp fun v m => ⟨m, by simp⟩
  | insert i s n ih =>
    rw [Finset.forall_mem_insert] at a x
    simpa only [Finset.prod_insert n] using
      iterate_R_ge_two o c a.1 (fun v m => Finset.analyticAt_fun_prod s fun j t => a.2 j t v m) x.1 (ih a.2 x.2)
end
variable {A : Type} {R : Subalgebra ℂ (A → ℂ)} {O : Set A} {φ : A → ℂ}
theorem eval_pair_in {d : Type} {a : A → d → ℂ} (h : ∀ i, (fun u => a u i) ∈ R) (P : MvPolynomial d ℂ) :
    (fun u => MvPolynomial.eval (a u) P) ∈ R := by
  induction P using MvPolynomial.induction_on with
  | C t => simp only [MvPolynomial.eval_C]; exact R.algebraMap_mem t
  | add P Q a b => simp only [map_add]; exact R.add_mem a b
  | mul_X P i a => simp only [map_mul, MvPolynomial.eval_X]; exact R.mul_mem a (h i)
def Q (R : Subalgebra ℂ (A → ℂ)) (O : Set A) : Subalgebra ℂ (A → ℂ) where
  carrier := {φ | ∃ d ∈ R, ∃ F ∈ R, ∀ x ∈ O, d x ≠ 0 ∧ φ x * d x = F x}
  mul_mem' := fun ⟨_, a, _, b, h⟩ ⟨_, a', _, b', h'⟩ => ⟨_, mul_mem a a', _, mul_mem b b', fun x m =>
    ⟨mul_ne_zero (h x m).1 (h' x m).1, by simp only [Pi.mul_apply, ← (h x m).2, ← (h' x m).2]; ring⟩⟩
  add_mem' := fun ⟨_, a, _, b, h⟩ ⟨_, a', _, b', h'⟩ => ⟨_, mul_mem a a', _, add_mem (mul_mem b a') (mul_mem b' a), fun x m =>
    ⟨mul_ne_zero (h x m).1 (h' x m).1, by simp only [Pi.mul_apply, Pi.add_apply, ← (h x m).2, ← (h' x m).2]; ring⟩⟩
  algebraMap_mem' := fun c => ⟨1, one_mem _, _, R.algebraMap_mem c, fun _ _ => ⟨one_ne_zero, mul_one _⟩⟩
theorem mem_quotient_of_mem (h : φ ∈ R) : φ ∈ Q R O := ⟨1, one_mem _, _, h, fun _ _ => ⟨one_ne_zero, mul_one _⟩⟩
theorem inv_mem_quotient (h : φ ∈ R) (n : ∀ x ∈ O, φ x ≠ 0) : (fun x => (φ x)⁻¹) ∈ Q R O :=
  ⟨_, h, 1, one_mem _, fun x m => ⟨n x m, inv_mul_cancel₀ (n x m)⟩⟩
theorem eq_mem_quotient {φ' : A → ℂ} (h : φ ∈ Q R O) (e : ∀ x ∈ O, φ' x = φ x) : φ' ∈ Q R O :=
  let ⟨d, a, F, b, h⟩ := h; ⟨d, a, F, b, fun x m => e x m ▸ h x m⟩
theorem comp_maps_to_mem_quotient {t : A → A} (h : φ ∈ Q R O) (r : ∀ F ∈ R, (fun x => F (t x)) ∈ R) (m : MapsTo t O O) : (fun x => φ (t x)) ∈ Q R O :=
  let ⟨d, a, F, b, h⟩ := h; ⟨_, r d a, _, r F b, fun _ u => h _ (m u)⟩

variable (product_at_index_definition : evaluation_range_property) {G : main_structure_unitary_approximation_setup} {m : Type} [Fintype m] (U : proper_analytic_action_data G m) {P : Ideal (MvPolynomial m ℂ)} (z : ideal_is_prime_zero_locus U P)
  (c : IsPreconnected U.Ω) (ne : U.Ω.Nonempty)
include product_at_index_definition z c ne
theorem analytic_image_zero_locus {φ : upper_triangle_function G → ℂ} (a : AnalyticOnNhd ℂ φ U.Ω) (t : chain_and_tails_property U φ) {ι : Type} (s : Finset ι) {f : ι → upper_triangle_function G → ℂ}
    (b : ∀ i ∈ s, AnalyticOnNhd ℂ (f i) U.Ω) (h : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∃ i ∈ s, φ (extend_action γ v) = f i v) :
    ∃ P' : Ideal (MvPolynomial (Option m) ℂ), MvPolynomial.zeroLocus ℂ P' = (fun v o => Option.elim o (φ v) (U.x v)) '' U.Ω := by
  have mu : ∀ γ', ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, extend_action (γ' * γ) v = extend_action γ' (extend_action γ v) := fun γ' γ u v m =>
    (((prove_group_action_analyticity G v).2 γ (U.unit_sum_preservation_hypothesis_r3 γ u v m)).2.2.2 γ').2
  let Λ : Subgroup (multiplicative_submultiplicative G) :=
    { carrier := {γ | γ ∈ U.Γ ∧ ∀ v ∈ U.Ω, φ (extend_action γ v) = φ v}
      one_mem' := ⟨one_mem _, fun v _ => congrArg φ (prove_group_action_analyticity G v).1⟩
      mul_mem' := fun x y => ⟨mul_mem x.1 y.1, fun v m => by rw [mu _ _ y.1 v m, x.2 _ (U.u_range_countable _ y.1 v m).1, y.2 v m]⟩
      inv_mem' := fun x => ⟨inv_mem x.1, fun v m => by
        rw [← x.2 _ (U.u_range_countable _ (inv_mem x.1) v m).1, ← mu _ _ (inv_mem x.1) v m, mul_inv_cancel, (prove_group_action_analyticity G v).1]⟩ }
  have k : ∀ γ : U.Γ, ∃ i : s, ∀ v ∈ U.Ω, φ (extend_action γ.1⁻¹ v) = f i v := fun γ => by_contra fun n => by
    obtain ⟨v, m, e⟩ := cone_module_from_family U.isOpen c s (f := fun i v => φ (extend_action γ.1⁻¹ v) - f i v) ne (fun i u v m =>
      ((a _ (U.u_range_countable _ (inv_mem γ.2) v m).1).comp ((prove_group_action_analyticity G v).2 _ (U.unit_sum_preservation_hypothesis_r3 _ (inv_mem γ.2) v m)).1).sub (b i u v m))
      fun i u => by_contra fun y => n ⟨⟨i, u⟩, fun v m => by_contra fun w => y ⟨v, m, sub_ne_zero.2 w⟩⟩
    obtain ⟨i, u, w⟩ := h _ (inv_mem γ.2) v m
    exact Finset.prod_ne_zero_iff.1 e i u (sub_eq_zero.2 w)
  choose k hk using k
  have : Finite (U.Γ ⧸ Λ.subgroupOf U.Γ) := .of_injective (fun q => k q.out) fun q q' (e : k _ = k _) =>
    (QuotientGroup.out_eq' q).symm.trans ((QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 <| show (q.out⁻¹ * q'.out).1 ∈ Λ from ⟨(q.out⁻¹ * q'.out).2, fun v m => by
      have s := (U.u_range_countable _ q'.out.2 v m).1
      refine (congrArg φ (mu q.out.1⁻¹ _ q'.out.2 v m)).trans ?_
      rw [hk _ _ s, e, ← hk _ _ s, ← mu _ _ q'.out.2 v m, inv_mul_cancel, (prove_group_action_analyticity G v).1]⟩)).trans (QuotientGroup.out_eq' q'))
  obtain ⟨U', -, e1, e2, P', -, g_inverse_lipschitz⟩ := product_at_index_definition G m U P Λ φ z c (fun _ u => u.1) Subgroup.finiteIndex_of_finite_quotient a (fun _ u => u.2) t
  exact ⟨P', by rw [g_inverse_lipschitz, e1, e2]⟩
theorem predicate_monotone_in_radius_v2 {ν : upper_triangle_function G → A} {x : A → m → ℂ} (analytic : ∀ F ∈ R, AnalyticOnNhd ℂ (fun v => F (ν v)) U.Ω) (no : MapsTo ν U.Ω O)
    (coordinate_condition_implies_unit_variable : ∀ v ∈ U.Ω, U.x v = x (ν v)) (root_group_element : ∀ i, (fun p => x p i) ∈ Q R O) (scale_integer_matrix : φ ∈ Q R O) (t : chain_and_tails_property U fun v => φ (ν v))
    {ι : Type} (s : Finset ι) {f : ι → A → ℂ} (b : ∀ i ∈ s, f i ∈ Q R O)
    (h : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∃ i ∈ s, φ (ν (extend_action γ v)) = f i (ν v)) {q} (hq : q ∈ O)
    (n : ∀ v ∈ U.Ω, x (ν v) = x q → φ (ν v) ≠ φ q) :
    ∃ F ∈ R, F q ≠ 0 ∧ ∀ p ∈ O, ∀ v ∈ U.Ω, x p = x (ν v) → φ p = φ (ν v) → F p = 0 := by
  have val_in_ring_of_int : ∀ φ ∈ Q R O, AnalyticOnNhd ℂ (fun v => φ (ν v)) U.Ω := fun φ ⟨d, a, F, b, h⟩ v m =>
    ((analytic F b v m).div (analytic d a v m) (h _ (no m)).1).congr ((U.isOpen.eventually_mem m).mono fun w u =>
      (div_eq_iff (h _ (no u)).1).2 (h _ (no u)).2.symm)
  obtain ⟨P', e⟩ := analytic_image_zero_locus product_at_index_definition U z c ne (val_in_ring_of_int φ scale_integer_matrix) t s (fun i u => val_in_ring_of_int _ (b i u)) h
  obtain ⟨T, t1, t2⟩ : ∃ T ∈ P', MvPolynomial.eval (fun o => Option.elim o (φ q) (x q)) T ≠ 0 := by_contra fun y =>
    let ⟨v, m, w⟩ := e.subset (show (fun o => Option.elim o (φ q) (x q)) ∈ _ from fun T u => by_contra fun w => y ⟨T, u, w⟩)
    n v m ((coordinate_condition_implies_unit_variable v m).symm.trans (funext fun i => congrFun w (some i))) (congrFun w none)
  obtain ⟨d, -, F, b, k⟩ := eval_pair_in (R := Q R O) (a := fun p o => Option.elim o (φ p) (x p)) (Option.rec scale_integer_matrix root_group_element) T
  refine ⟨F, b, (k q hq).2 ▸ mul_ne_zero t2 (k q hq).1, fun p u v m e1 e2 => (k p u).2 ▸ mul_eq_zero_of_left ?_ _⟩
  simp only [e1, e2, ← coordinate_condition_implies_unit_variable v m]
  exact e.ge ⟨v, m, rfl⟩ T t1
end

open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L Set
variable {n : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ μ μ' : vec_2 n ℂ} {Γ Λ : Subgroup (gl_int n)} {A W : Set (vec_2 n ℂ)} {R : Subalgebra ℂ (vec_2 n ℂ → ℂ)}
def galois_span (Γ : Subgroup (gl_int n)) (A : Set (vec_2 n ℂ)) : Set (vec_2 n ℂ) := {q | ∃ γ ∈ Γ, ∃ p ∈ A, q = gl_int_to_matrix_R ℂ γ *ᵥ p}
def ad_invariant_set (D : theta_structure_torus_fourier_theta_series n) (W : Set (vec_2 n ℂ)) : Prop := ∀ s ∈ theta_series_lie_algebra.span_rational_set ℂ (D.u : Set (vec_2 n ℚ)), ∀ μ ∈ W, (1 + ad D.L ℂ s) *ᵥ μ ∈ W
theorem action_mul_compat_quotient_subalgebra_separation (γ δ : gl_int n) (μ : vec_2 n ℂ) : gl_int_to_matrix_R ℂ (γ * δ) *ᵥ μ = gl_int_to_matrix_R ℂ γ *ᵥ gl_int_to_matrix_R ℂ δ *ᵥ μ := by rw [gl_int_to_matrix_R_mul, mulVec_mulVec]
theorem action_identity_compat (μ : vec_2 n ℂ) : gl_int_to_matrix_R ℂ (1 : gl_int n) *ᵥ μ = μ := by rw [gl_int_to_matrix_R_one, one_mulVec]
theorem subset_group_action_span : W ⊆ galois_span Γ W := fun p u => ⟨1, one_mem _, p, u, (action_identity_compat p).symm⟩
theorem group_action_span_idempotent : galois_span Γ (galois_span Γ W) = galois_span Γ W := Subset.antisymm
  (fun _ ⟨γ, u, _, ⟨δ, v, p, w, e⟩, e'⟩ => ⟨γ * δ, mul_mem u v, p, w, by rw [action_mul_compat_quotient_subalgebra_separation, ← e, e']⟩) subset_group_action_span
theorem equiv_eq_group_action_span (h : ad_invariant_set D W) : theta_series_lie_algebra.relation_image_theta_series_lie_algebra (Eqv D Γ) W = galois_span Γ W := Subset.antisymm
  (fun _ ⟨p, u, γ, v, s, w, e⟩ => ⟨γ, v, _, h s w p u, e.trans (mulVec_mulVec _ _ _).symm⟩)
  fun _ ⟨γ, v, p, u, e⟩ => ⟨p, u, γ, v, 0, zero_mem _, by rw [ad_zero_simultaneous_diagonalization_lie, add_zero, mul_one, e]⟩
theorem ad_invariant_of : ad_invariant_set D.bot_2 W := fun s u μ m => by
  rwa [show s = 0 from (Submodule.span_le (p := ⊥)).2 (forall_mem_image.2 fun x v => by
    rw [show x = 0 from v]; exact funext fun _ => Rat.cast_zero) u, ad_zero_simultaneous_diagonalization_lie, add_zero, one_mulVec]
theorem equiv_iff_group_action_lie_algebra_and_group_action : Eqv D.bot_2 Γ μ μ' ↔ ∃ γ ∈ Γ, μ' = gl_int_to_matrix_R ℂ γ *ᵥ μ := by
  simpa [theta_series_lie_algebra.relation_image_theta_series_lie_algebra, galois_span] using Set.ext_iff.1 (equiv_eq_group_action_span (Γ := Γ) (ad_invariant_of (D := D) (W := {μ}))) μ'
theorem scalar_mul_preserves_module_quotient_subalgebra_separation (a : galois_scheme_definitions D μ₀ Γ) {γ} (u : γ ∈ Γ) (m : μ ∈ affine_set D μ₀) : gl_int_to_matrix_R ℂ γ *ᵥ μ ∈ affine_set D μ₀ :=
  (a.1 γ u).2.2.2.le ⟨μ, m, congrArg (· *ᵥ μ) (Matrix.ext fun _ _ => ofReal_intCast _)⟩
theorem finite_transversal (a : galois_scheme_definitions D μ₀ Γ) (a' : galois_scheme_definitions D μ₀ Λ) (le : Λ ≤ Γ) :
    ∃ s : Finset (gl_int n), (∀ t ∈ s, t ∈ Γ) ∧ ∀ γ ∈ Γ, ∃ t ∈ s, t * γ ∈ Λ := by
  obtain ⟨T, f, h⟩ := a'.2
  refine ⟨((f.preimage inv_injective.injOn).inter_of_left Γ).toFinset, fun t u => ((Finite.mem_toFinset _).1 u).2, fun γ u => ?_⟩
  obtain ⟨t, v, w⟩ := h γ (a.1 γ u)
  exact ⟨t⁻¹, (Finite.mem_toFinset _).2 ⟨by simpa using v, (Γ.mul_mem_cancel_right u).1 (le w)⟩, w⟩
def involutive_structure (D : theta_structure_torus_fourier_theta_series n) (μ₀ : vec_2 n ℂ) (R : Subalgebra ℂ (vec_2 n ℂ → ℂ)) (W : Set (vec_2 n ℂ)) : Prop := ∀ q ∈ affine_set D μ₀, q ∉ W → ∃ F ∈ R, F q ≠ 0 ∧ ∀ p ∈ W, F p = 0
variable (D μ₀ Γ R) in
structure matrix_inverse_data {G : group_action_analytic_solution.main_structure_unitary_approximation_setup} (ν : group_action_analytic_solution.upper_triangle_function G → vec_2 n ℂ) {m : Type} [Fintype m] (U : group_action_analytic_solution.proper_analytic_action_data G m) (O : Set (vec_2 n ℂ)) (x : vec_2 n ℂ → m → ℂ) : Prop where
  op : ∃ h ∈ R, O = {μ ∈ affine_set D μ₀ | h μ ≠ 0}
  zc : (U.Ω.Nonempty → ∃ P, group_action_analytic_solution.ideal_is_prime_zero_locus U P) ∧ IsPreconnected U.Ω ∧ U.Ω = G.X ∩ ν ⁻¹' O
  coordinate_condition_implies_unit_variable : (∀ v ∈ U.Ω, U.x v = x (ν v)) ∧ ∀ i, (fun p => x p i) ∈ Q R O
  st : ∀ γ ∈ Γ, ∀ μ ∈ O, gl_int_to_matrix_R ℂ γ *ᵥ μ ∈ O ∧ x (gl_int_to_matrix_R ℂ γ *ᵥ μ) = x μ
  sep : ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → ∃ γ ∈ Γ, ν v' = gl_int_to_matrix_R ℂ γ *ᵥ ν v
  real_to_complex : ∀ Λ ≤ Γ, ∀ F ∈ eval_family_on_support D.bot_2 μ₀ Λ, ∃ φ ∈ Q R O, (∀ μ ∈ O, φ μ = 0 ↔ F μ = 0) ∧
    (∀ γ ∈ Λ, ∀ μ ∈ affine_set D μ₀, φ (gl_int_to_matrix_R ℂ γ *ᵥ μ) = φ μ) ∧ group_action_analytic_solution.chain_and_tails_property U fun v => φ (ν v)
variable (D μ₀ Γ A R) in
structure good_data {G : group_action_analytic_solution.main_structure_unitary_approximation_setup} (ν : group_action_analytic_solution.upper_triangle_function G → vec_2 n ℂ) : Prop where
  ar : galois_scheme_definitions D μ₀ Γ
  im : Convex ℝ G.X ∧ ν '' G.X = A ∧ A ⊆ affine_set D μ₀
  analytic : ∀ F ∈ R, AnalyticOnNhd ℂ (fun v => F (ν v)) G.X
  cl : involutive_structure D μ₀ R (galois_span Γ A)
  ch : ∀ p ∈ A, ∃ (m : Type) (_ : Fintype m) (U : group_action_analytic_solution.proper_analytic_action_data G m), ∃ O x, p ∈ O ∧ matrix_inverse_data D μ₀ Γ R ν U O x
variable (c : ∀ γ ∈ Γ, ∀ F ∈ R, (fun μ => F (gl_int_to_matrix_R ℂ γ *ᵥ μ)) ∈ R)
include c
theorem up (a : galois_scheme_definitions D μ₀ Γ) (a' : galois_scheme_definitions D μ₀ Λ) (le : Λ ≤ Γ) (h : involutive_structure D μ₀ R (galois_span Λ A)) : involutive_structure D μ₀ R (galois_span Γ A) := fun q m y => by
  obtain ⟨s, s1, s2⟩ := finite_transversal a a' le
  choose! F f1 f2 l_fixes_vector_c using fun t (u : t ∈ s) => h _ (scalar_mul_preserves_module_quotient_subalgebra_separation a (s1 t u) m) fun ⟨l, v, p, w, e⟩ =>
    y ⟨t⁻¹ * l, mul_mem (inv_mem (s1 t u)) (le v), p, w, by rw [action_mul_compat_quotient_subalgebra_separation, ← e, ← action_mul_compat_quotient_subalgebra_separation, inv_mul_cancel, action_identity_compat]⟩
  refine ⟨_, prod_mem fun t u => c t (s1 t u) _ (f1 t u), ?_, fun _ ⟨γ, u, p, w, e⟩ => ?_⟩ <;> rw [Finset.prod_apply]
  · exact Finset.prod_ne_zero_iff.2 f2
  · obtain ⟨t, v, z⟩ := s2 γ u
    exact Finset.prod_eq_zero v (l_fixes_vector_c t v _ ⟨_, z, p, w, by rw [action_mul_compat_quotient_subalgebra_separation, e]⟩)
variable (product_at_index_definition : evaluation_range_property) (embed_to_r_vector : separation_and_eigenvalue_conditions) (h₀ : μ₀ ∈ special_mu_set D) {G : group_action_analytic_solution.main_structure_unitary_approximation_setup} {ν : group_action_analytic_solution.upper_triangle_function G → vec_2 n ℂ} (k : good_data D μ₀ Γ A R ν)
include product_at_index_definition embed_to_r_vector h₀ k
theorem teichmuller_downward (a' : galois_scheme_definitions D μ₀ Λ) (le : Λ ≤ Γ) : involutive_structure D μ₀ R (galois_span Λ A) := fun q m y => by
  by_cases z : q ∈ galois_span Γ A
  swap
  · exact (k.cl q m z).imp fun F u => ⟨u.1, u.2.1, fun _ ⟨γ, v, w⟩ => u.2.2 _ ⟨γ, le v, w⟩⟩
  obtain ⟨γ₀, u₀, p, w₀, e₀⟩ := z
  obtain ⟨ι, _, U, O, x, proj_omega_action, ⟨h, h1, e_maps_into_O⟩, ⟨z, cn, om⟩, coordinate_condition_implies_unit_variable, st, sep, real_to_complex⟩ := k.ch p w₀
  obtain ⟨s, s1, s2⟩ := finite_transversal k.ar a' le
  replace s2 : ∀ γ ∈ Γ, ∃ t ∈ s, ∃ l ∈ Λ, ∀ μ, gl_int_to_matrix_R ℂ t *ᵥ μ = gl_int_to_matrix_R ℂ l *ᵥ gl_int_to_matrix_R ℂ γ *ᵥ μ := fun γ u =>
    let ⟨t, v, w⟩ := s2 _ (inv_mem u); ⟨t, v, _, w, fun μ => by rw [← action_mul_compat_quotient_subalgebra_separation, inv_mul_cancel_right]⟩
  obtain ⟨F, f1, f2, l_fixes_vector_c⟩ := (embed_to_r_vector n D.bot_2 μ₀ h₀ Λ a').2 q m ((fun t => gl_int_to_matrix_R ℂ t *ᵥ q) '' s ∩ {p | ¬ Eqv D.bot_2 Λ p q})
    (fun _ ⟨⟨t, u, e⟩, _⟩ => e ▸ scalar_mul_preserves_module_quotient_subalgebra_separation k.ar (s1 t u) m) ((s.finite_toSet.image _).inter_of_left _) fun ⟨_, u, v⟩ => u.2 v
  obtain ⟨φ, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ := real_to_complex Λ le F f1
  have bound_chain_for : ∀ v ∈ U.Ω, ν v ∈ A := fun v u => k.im.2.1.le ⟨v, (om.le u).1, rfl⟩
  have exponential_growth_bounds_4 : ∀ p ∈ A, p ∈ O → ∃ v ∈ U.Ω, ν v = p := fun p u o =>
    let ⟨v, a, b⟩ := k.im.2.1.ge u; ⟨v, om.ge ⟨a, b.symm.subst (motive := (· ∈ O)) o⟩, b⟩
  obtain ⟨v₀, m₀, rfl⟩ := exponential_growth_bounds_4 p w₀ proj_omega_action
  obtain ⟨P, z⟩ := z ⟨v₀, m₀⟩
  have select_dimension := st _ u₀ _ proj_omega_action
  rw [← e₀] at select_dimension
  obtain ⟨T, t1, t2, sum_bounded_by_next_growth⟩ := predicate_monotone_in_radius_v2 product_at_index_definition U z cn ⟨v₀, m₀⟩ (fun F u => (k.analytic F u).mono fun _ v => (om.le v).1) (fun _ v => (om.le v).2) coordinate_condition_implies_unit_variable.1 coordinate_condition_implies_unit_variable.2 g1 analytic_zeta_polynomial_dependence_result
    s (f := fun t μ => φ (gl_int_to_matrix_R ℂ t *ᵥ μ)) (fun t u => comp_maps_to_mem_quotient g1 (c t (s1 t u)) fun μ o => (st t (s1 t u) μ o).1)
    (fun g u v o => by
      obtain ⟨γ, a, b⟩ := sep v o _ (U.u_range_countable g u v o).1 (U.u_range_countable g u v o).2.symm
      obtain ⟨t, i, l, j, e⟩ := s2 γ a
      exact ⟨t, i, by rw [b, e, eta2_over_eta3_cubed l j _ (scalar_mul_preserves_module_quotient_subalgebra_separation k.ar a (k.im.2.2 (bound_chain_for v o)))]⟩) select_dimension.1 fun v o e1 e2 => by
      obtain ⟨γ, a, b⟩ := sep v₀ m₀ v o (by rw [coordinate_condition_implies_unit_variable.1 v o, coordinate_condition_implies_unit_variable.1 v₀ m₀, e1, select_dimension.2])
      obtain ⟨t, i, l, j, e⟩ := s2 _ (mul_mem a (inv_mem u₀))
      replace e : gl_int_to_matrix_R ℂ t *ᵥ q = gl_int_to_matrix_R ℂ l *ᵥ ν v := by rw [e, e₀, ← action_mul_compat_quotient_subalgebra_separation _ γ₀, inv_mul_cancel_right, b]
      refine f2 ((g2 q select_dimension.1).1 ?_)
      rw [← e2, ← eta2_over_eta3_cubed l j _ (k.im.2.2 (bound_chain_for v o)), ← e]
      refine (g2 _ (st t (s1 t i) q select_dimension.1).1).2 (l_fixes_vector_c _ ⟨⟨t, i, rfl⟩, fun r => ?_⟩)
      obtain ⟨l', j', e'⟩ := equiv_iff_group_action_lie_algebra_and_group_action.1 r
      exact y ⟨l' * l, mul_mem j' j, _, bound_chain_for v o, by rw [action_mul_compat_quotient_subalgebra_separation, ← e, ← e']⟩
  refine ⟨_, mul_mem t1 h1, mul_ne_zero t2 (e_maps_into_O.le select_dimension.1).2, fun p' ⟨l, j, p, w, e⟩ => mul_eq_zero.2 (or_iff_not_imp_right.2 fun r => ?_)⟩
  have o' : p' ∈ O := e_maps_into_O.ge ⟨e ▸ scalar_mul_preserves_module_quotient_subalgebra_separation a' j (k.im.2.2 w), r⟩
  have o := (st _ (le (inv_mem j)) _ o').1
  rw [e, ← action_mul_compat_quotient_subalgebra_separation, inv_mul_cancel, action_identity_compat] at o
  obtain ⟨v, m', rfl⟩ := exponential_growth_bounds_4 p w o
  exact sum_bounded_by_next_growth _ o' v m' (e ▸ (st l (le j) _ o).2) (e ▸ eta2_over_eta3_cubed l j _ (k.im.2.2 w))
end automorphic_transfer_framework.Sc
