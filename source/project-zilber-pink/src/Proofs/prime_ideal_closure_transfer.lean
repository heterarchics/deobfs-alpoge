import Proofs.pair_map_analyticity
import Proofs.product_property_integrality
import Proofs.homogeneous_closure_proportional

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.T
open MvPolynomial Filter Topology Set matrix_quadratic_form_bounds.F
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open automorphic_transfer_framework.T (separation_iff_pointwise membership_propagation)
open automorphic_transfer_framework.M (trivial_parameters)
open automorphic_transfer_framework.teichmuller_lifting_and_ramification (frac_ring_poly_relation_is_symmetric nonzero_equivalence relation_trans_bounded_dependence_structure theta_ratio_equality mem_ideal_iff_eval_vanishes)
variable {A A' κ κ' : Type}

def valuation_divisibility_property_bounded_integer_matrix_constructions : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) h, P.IsPrime → h ∉ P →
  zeroLocus ℂ P ⊆ closure {y ∈ zeroLocus ℂ P | eval y h ≠ 0}
theorem den (sp : sl2_decomposition_existence) (bounded_of_succ : valuation_divisibility_property_bounded_integer_matrix_constructions) [Fintype κ] {R : Type} [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    (φ : MvPolynomial κ ℂ →ₐ[ℂ] R) {h : R} (h0 : h ≠ 0) :
    zeroLocus ℂ (RingHom.ker φ) ⊆ closure {y | ∃ ψ : R →+* ℂ, ψ h ≠ 0 ∧ ∀ f, ψ (φ f) = eval y f} := by
  have : Algebra.FiniteType φ.range R := .of_restrictScalars_finiteType ℂ _ _
  obtain ⟨⟨_, d, rfl⟩, d0, hd⟩ := sp φ.range R Subtype.val_injective h h0
  refine (bounded_of_succ κ _ d (RingHom.ker_isPrime φ) fun z => d0 (Subtype.ext z)).trans (closure_mono fun y ⟨u, v⟩ => ?_)
  obtain ⟨χ, e⟩ : ∃ χ : φ.range →+* ℂ, ∀ f, χ (φ.rangeRestrict f) = eval y f :=
    ⟨φ.rangeRestrict.toRingHom.liftOfSurjective φ.rangeRestrict_surjective ⟨eval y, fun f z => u f (congrArg Subtype.val z)⟩,
      fun f => RingHom.liftOfRightInverse_comp_apply _ _ _ _ f⟩
  obtain ⟨ψ, a, b⟩ := hd ℂ χ ((e d).trans_ne v)
  exact ⟨ψ, a, fun f => (b (φ.rangeRestrict f)).trans (e f)⟩
theorem p_adic_lift_bound (sp : sl2_decomposition_existence) (bounded_of_succ : valuation_divisibility_property_bounded_integer_matrix_constructions) [Fintype κ] [Fintype κ'] {P : Ideal (MvPolynomial κ' ℂ)} (pr : P.IsPrime) (Q : κ → MvPolynomial κ' ℂ) {g h}
    (g_at_base : g ∉ P) (h0 : h ∉ P) {y : κ → ℂ}
    (hy : ∀ f, (∀ x ∈ zeroLocus ℂ P, eval x g ≠ 0 → eval (fun i => eval x (Q i) / eval x g) f = 0) → eval y f = 0) :
    y ∈ closure {y | ∃ x ∈ zeroLocus ℂ P, eval x g ≠ 0 ∧ eval x h ≠ 0 ∧ y = fun i => eval x (Q i) / eval x g} := by
  have le := powers_le_nonZeroDivisors_of_noZeroDivisors (x := Ideal.Quotient.mk P g) (mt Ideal.Quotient.eq_zero_iff_mem.1 g_at_base)
  let R := Localization.Away (Ideal.Quotient.mk P g)
  have : IsDomain R := IsLocalization.isDomain_localization le
  have : Algebra.FiniteType ℂ R := .trans (S := MvPolynomial κ' ℂ ⧸ P) inferInstance inferInstance
  let ι : MvPolynomial κ' ℂ →+* R := (algebraMap _ R).comp (Ideal.Quotient.mk P)
  obtain ⟨v, inv_apply_2⟩ : ∃ v, ι g * v = 1 := ⟨_, IsLocalization.Away.mul_invSelf (Ideal.Quotient.mk P g)⟩
  let φ : MvPolynomial κ ℂ →ₐ[ℂ] R := aeval fun i => ι (Q i) * v
  have cc : ∀ z, φ (C z) = ι (C z) := fun z => (algHom_C φ z).trans (IsScalarTower.algebraMap_apply ℂ (MvPolynomial κ' ℂ ⧸ P) R z)
  have key : ∀ (ψ : R →+* ℂ) x, (∀ G, ψ (ι G) = eval x G) → eval x g ≠ 0 ∧ ∀ i, ψ (φ (X i)) = eval x (Q i) / eval x g := fun ψ x e => by
    have := congrArg ψ inv_apply_2
    rw [map_mul, map_one, e] at this
    exact ⟨left_ne_zero_of_mul_eq_one this, fun i => by rw [aeval_X, map_mul, e, eq_inv_of_mul_eq_one_right this, div_eq_mul_inv]⟩
  refine closure_mono ?_ (den sp bounded_of_succ φ (h := ι h) (fun z => h0 (Ideal.Quotient.eq_zero_iff_mem.1 (IsLocalization.injective R le
    (z.trans (map_zero _).symm)))) fun f z => hy f fun x u w => ?_)
  · rintro y ⟨ψ, a, b⟩
    have e : ∀ G, ψ (ι G) = eval (fun i => ψ (ι (X i))) G := RingHom.congr_fun (f := ψ.comp ι)
      (ringHom_ext (fun z => ((congrArg ψ (cc z)).symm.trans (b _)).trans ((eval_C z).trans (eval_C z).symm)) fun i => by rw [eval_X]; rfl)
    refine ⟨_, fun G m => (e G).symm.trans ?_, (key ψ _ e).1, e h ▸ a, funext fun i => ((b _).trans (eval_X i)).symm.trans ((key ψ _ e).2 i)⟩
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 m, map_zero, map_zero]
  · obtain ⟨ψ, e⟩ : ∃ ψ : R →+* ℂ, ∀ G, ψ (ι G) = eval x G :=
      ⟨IsLocalization.Away.lift (Ideal.Quotient.mk P g) (g := Ideal.Quotient.lift P (eval x) u) (Ne.isUnit w),
        fun G => IsLocalization.Away.lift_eq _ _ _⟩
    refine (RingHom.congr_fun (f := ψ.comp φ) (ringHom_ext (fun z => ((congrArg ψ (cc z)).trans (e _)).trans
      ((eval_C z).trans (eval_C z).symm)) fun i => ((key ψ x e).2 i).trans (by rw [eval_X])) f).symm.trans ?_
    exact (congrArg ψ z).trans (map_zero _)
theorem complex_vector_self_inner (v : κ → ℂ) : valid_params_probabilistic_independence_bounds v v := ⟨1, one_ne_zero, (one_smul _ _).symm⟩
theorem hyp (X : Set A) (Θ : A → κ → ℂ) {n : ℕ} {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous n) :
    ring_like_structure_on_relation X (theta_specialization Θ) {p ∈ X | eval (Θ p) P = 0} :=
  separation_iff_pointwise.2 ⟨fun _ u => u.1, fun _ a b => ⟨n, P, h, fun _ u => u.2, fun z => b ⟨a, z⟩⟩⟩

variable (X : Set A) (X' : Set A') (Θ : A → κ → ℂ) (tiling_type : A' → κ' → ℂ) (J : A → A')
def up (Z : Set A) : Set A' := {w ∈ X' | ∃ p ∈ Z, valid_params_probabilistic_independence_bounds (tiling_type (J p)) (tiling_type w)}
def downward_map (W : Set A') : Set A := {q ∈ X | ∃ p ∈ X, valid_params_probabilistic_independence_bounds (Θ p) (Θ q) ∧ J p ∈ W}
variable [TopologicalSpace A]
structure transfer_structure_embedding_tower_proportionality : Prop where
  monomial_to_poly : ∃ 𝒯, presentation_data_descent_data_frobenius_lifting X Θ 𝒯
  h_exists_13 : ∃ 𝒯, presentation_data_descent_data_frobenius_lifting X' tiling_type 𝒯
  mem : MapsTo J X X'
  cl : ring_like_structure_on_relation X' (theta_specialization tiling_type) (up X' tiling_type J X)
  reg : ∀ p ∈ X, ∃ (m : ℕ) (μ : A → ℂ), μ p ≠ 0 ∧ ∀ i, ∃ Q : MvPolynomial κ' ℂ,
    Q.IsHomogeneous m ∧ ∀ q ∈ X, eval (tiling_type (J q)) Q = μ q * Θ q i
  fin : ∀ W, ring_like_structure_on_relation X' (theta_specialization tiling_type) W → ∃ 𝒞 : Set (Set A'), 𝒞.Finite ∧
    (∀ Y ∈ 𝒞, ring_like_structure_on_relation X' (theta_specialization tiling_type) Y ∧ dim X' (theta_specialization tiling_type) Y = dim X' (theta_specialization tiling_type) W) ∧ ∀ q ∈ X, q ∈ downward_map X Θ J W ↔ J q ∈ ⋃₀ 𝒞
  matrix_entry_bound_conjTranspose : (∀ c, ContinuousOn (Θ · c) X) ∧ ∀ c, ContinuousOn (fun p => tiling_type (J p) c) X
  coannihilator_map_to_series : ∀ p ∈ X, ∀ c, Θ p c ≠ 0 → ∃ K ⊆ X, IsCompact K ∧
    ∀ᶠ u in 𝓝 (proportional_entries_from Θ c p), ∀ z ∈ X, Θ z c ≠ 0 → proportional_entries_from Θ c z = u → ∃ q ∈ K, valid_params_probabilistic_independence_bounds (Θ q) (Θ z)
variable {X X' Θ tiling_type J} (h : transfer_structure_embedding_tower_proportionality X X' Θ tiling_type J) {V Z : Set A} {W W' : Set A'}
include h
theorem transfer_structure_embedding_tower_proportionality.theta_proportionality {p q : A} (a : p ∈ X) (b : q ∈ X) : valid_params_probabilistic_independence_bounds (tiling_type (J p)) (tiling_type (J q)) → valid_params_probabilistic_independence_bounds (Θ p) (Θ q) := by
  rintro ⟨s, s0, e⟩
  obtain ⟨m, μ, m0, k⟩ := h.reg p a
  have w : ∀ i, μ q * Θ q i = s ^ m * μ p * Θ p i := fun i => by
    obtain ⟨Q, u, v⟩ := k i
    rw [← v q b, e, almost_complex_lattice_automorphic.solution_constraints.hom_preserves_smul u, v p a, mul_assoc]
  obtain ⟨i, n⟩ := Function.ne_iff.1 (h.monomial_to_poly.choose_spec.ne p a)
  have z := mul_ne_zero (pow_ne_zero m s0) m0
  have q0 : μ q ≠ 0 := left_ne_zero_of_mul ((w i).trans_ne (mul_ne_zero z n))
  exact ⟨s ^ m * μ p / μ q, div_ne_zero z q0, funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← w, mul_div_cancel_left₀ _ q0]⟩
theorem transfer_structure_embedding_tower_proportionality.prime_element_implies_membership (c : ring_like_structure_on_relation X (theta_specialization Θ) Z) : ring_like_structure_on_relation X' (theta_specialization tiling_type) (up X' tiling_type J Z) := separation_iff_pointwise.2 ⟨fun _ u => u.1, fun w a n => by
  by_cases y : w ∈ up X' tiling_type J X
  · obtain ⟨-, p, u, v⟩ := y
    obtain ⟨k, P, hP, z, z0⟩ := (separation_iff_pointwise.1 (automorphic_transfer_framework.T.lift (φ' := fun q => tiling_type (J q)) c h.reg)).2 p u fun m => n ⟨a, p, m, v⟩
    exact ⟨k, P, hP, fun q ⟨_, t, m, e⟩ => (trivial_parameters hP e).2 (z t m), mt (trivial_parameters hP v).1 z0⟩
  · obtain ⟨k, P, hP, z, z0⟩ := (separation_iff_pointwise.1 h.cl).2 w a y
    exact ⟨k, P, hP, fun q ⟨o, t, m, e⟩ => z q ⟨o, t, (separation_iff_pointwise.1 c).1 m, e⟩, z0⟩⟩
theorem transfer_structure_embedding_tower_proportionality.ex (c : ring_like_structure_on_relation X' (theta_specialization tiling_type) W) (s : W ⊆ up X' tiling_type J X) {w} (m : w ∈ W) :
    ∃ p ∈ downward_map X Θ J W, J p ∈ W ∧ valid_params_probabilistic_independence_bounds (tiling_type (J p)) (tiling_type w) :=
  let ⟨_, p, u, v⟩ := s m
  have t := membership_propagation c m (h.mem u) (frac_ring_poly_relation_is_symmetric v)
  ⟨p, ⟨u, p, u, complex_vector_self_inner _, t⟩, t, v⟩
theorem transfer_structure_embedding_tower_proportionality.subset_of_z (c : ring_like_structure_on_relation X (theta_specialization Θ) Z) (s : W ⊆ up X' tiling_type J Z) : downward_map X Θ J W ⊆ Z := fun _ ⟨a, _, b, e, m⟩ =>
  let ⟨_, _, u, v⟩ := s m
  membership_propagation c (membership_propagation c u b (h.theta_proportionality ((separation_iff_pointwise.1 c).1 u) b v)) a e
variable [Fintype κ] [Fintype κ'] [T2Space A] (G : theta_series_lie_algebra.composite_prop_bundle)
include G
omit [Fintype κ] in
theorem transfer_structure_embedding_tower_proportionality.annihilator_is_zero (c : ring_like_structure_on_relation X' (theta_specialization tiling_type) W) {K : Set A} (s : K ⊆ X) (k : IsCompact K) : IsCompact (K ∩ downward_map X Θ J W) := by
  obtain ⟨𝒞, f, a, b⟩ := h.fin W c
  obtain ⟨T, t, e⟩ := ((G.f.height_bound_implies_2 _ _ _ (G.f.dimension_equals_height _ _ _ _ _ h.h_exists_13.choose_spec).1).2.2.1 𝒞 f fun Y u => (a Y u).1).1
  convert k.inter_right (isClosed_biInter (s := T) (f := fun F => K ∩ (fun p => F (J p)) ⁻¹' {0}) fun F u => ?_) using 1
  · exact Set.ext fun q => and_congr_right fun m => (b q (s m)).trans (by
      rw [e]; exact ⟨fun u => mem_biInter fun F v => ⟨m, u.2 F v⟩, fun u => ⟨h.mem (s m), fun F v => (mem_iInter₂.1 u F v).2⟩⟩)
  · obtain ⟨_, P, -, -, rfl⟩ := t u
    exact ((P.continuous_eval.comp_continuousOn (continuousOn_pi.2 h.matrix_entry_bound_conjTranspose.2)).mono s).preimage_isClosed_of_isClosed k.isClosed
      isClosed_singleton
variable (bounded_of_succ : valuation_divisibility_property_bounded_integer_matrix_constructions)
include bounded_of_succ
theorem transfer_structure_embedding_tower_proportionality.is_prime (o : is_irreducible_component_irreducible_component_dimension_3 X' (theta_specialization tiling_type) W) (s : W ⊆ up X' tiling_type J X) : ring_like_structure_on_relation X (theta_specialization Θ) (downward_map X Θ J W) :=
    separation_iff_pointwise.2 ⟨fun _ u => u.1, fun p a n => by_contra fun z => n (by
  have z : ∀ k (P : MvPolynomial κ ℂ), P.IsHomogeneous k → (∀ q ∈ downward_map X Θ J W, eval (Θ q) P = 0) → eval (Θ p) P = 0 :=
    fun k P u v => by_contra fun w => z ⟨k, P, u, v, w⟩
  obtain ⟨𝒯, monomial_to_poly⟩ := h.monomial_to_poly
  obtain ⟨hl_bound, h_exists_13⟩ := h.h_exists_13
  obtain ⟨c, c0⟩ := Function.ne_iff.1 (monomial_to_poly.ne p a)
  obtain ⟨q₀, b, q0, w_is_grade_zero⟩ : ∃ q ∈ X, Θ q c ≠ 0 ∧ J q ∈ W := by_contra fun y => c0 ((eval_X c).symm.trans (z 1 _ (isHomogeneous_X ℂ c)
    fun q ⟨_, t, u, e, m⟩ => (eval_X c).trans (by_contra fun x => y ⟨t, u, nonzero_equivalence e x, m⟩)))
  obtain ⟨m, μ, m0, k⟩ := h.reg q₀ b
  choose Q hQ modular_e4 using k
  obtain ⟨c', c1⟩ := Function.ne_iff.1 (h_exists_13.ne _ (h.mem b))
  obtain ⟨matrix_right_inverse, matrix_left_inverse⟩ := (G.f.clifford_identities _ _ X' tiling_type hl_bound h_exists_13).2 c'
  obtain ⟨pr, hW, T, t, χ⟩ := matrix_right_inverse W o ⟨_, w_is_grade_zero, c1⟩
  have ev : ∀ q ∈ X, ∀ i, eval (proportional_entries_from tiling_type c' (J q)) (Q i) = (tiling_type (J q) c')⁻¹ ^ m * μ q * Θ q i := fun q u i => by
    rw [mul_assoc, ← modular_e4 i q u, ← almost_complex_lattice_automorphic.solution_constraints.hom_preserves_smul (hQ i)]
    exact congrArg (eval · _) (funext fun _ => div_eq_inv_mul _ _)
  have scaling_factor_existence : ∀ q ∈ X, eval (proportional_entries_from tiling_type c' (J q)) (Q c) ≠ 0 → Θ q c ≠ 0 ∧
      (fun i => eval (proportional_entries_from tiling_type c' (J q)) (Q i) / eval (proportional_entries_from tiling_type c' (J q)) (Q c)) = proportional_entries_from Θ c q := fun q u v => by
    simp only [ev q u] at v ⊢
    exact ⟨right_ne_zero_of_mul v, funext fun i => mul_div_mul_left _ _ (left_ne_zero_of_mul v)⟩
  have nz : ∀ q ∈ X, eval (tiling_type (J q)) (.X c' * Q c) ≠ 0 → tiling_type (J q) c' ≠ 0 ∧ eval (proportional_entries_from tiling_type c' (J q)) (Q c) ≠ 0 := fun q u v => by
    rw [map_mul, eval_X, modular_e4 c q u, mul_ne_zero_iff] at v
    exact ⟨v.1, by rw [ev q u, mul_assoc]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero v.1)) v.2⟩
  have n0 : eval (tiling_type (J q₀)) (.X c' * Q c) ≠ 0 := by rw [map_mul, eval_X, modular_e4 c _ b]; exact mul_ne_zero c1 (mul_ne_zero m0 q0)
  have hc := (isHomogeneous_X ℂ c').mul (hQ c)
  suffices cl : proportional_entries_from Θ c p ∈ closure (proportional_entries_from Θ c '' {z ∈ downward_map X Θ J W | Θ z c ≠ 0}) by
    obtain ⟨K, s1, s2, cancellation_mod_three⟩ := h.coannihilator_map_to_series p a c c0
    obtain ⟨q, ⟨u, -, q', u', e', v⟩, w, e⟩ := automorphic_transfer_framework.teichmuller_lifting_and_ramification.zmod_char_group_homomorphism (W := downward_map X Θ J W) (h.annihilator_is_zero G o.1 s1 s2) (fun x u => monomial_to_poly.ne x (s1 u.1))
      (fun c => (h.matrix_entry_bound_conjTranspose.1 c).mono fun x u => s1 u.1) (cancellation_mod_three.mono fun y u x ⟨v, t, t1, t2, sum_bounded_by_next_growth⟩ w e => let ⟨q, k, l⟩ := u x v w e
        ⟨q, ⟨k, s1 k, t, t1, relation_trans_bounded_dependence_structure t2 (frac_ring_poly_relation_is_symmetric l), sum_bounded_by_next_growth⟩, l⟩) cl
    exact ⟨a, q', u', relation_trans_bounded_dependence_structure e' (theta_ratio_equality w c0 e), v⟩
  refine closure_mono ?_ (p_adic_lift_bound G.f.nonzero_divisor_lifting bounded_of_succ pr Q (fun x => (nz _ b n0).2 (mem_ideal_iff_eval_vanishes.1 x _ w_is_grade_zero c1)) χ fun f y => ?_)
  · rintro _ ⟨x, u, v, w, rfl⟩
    obtain ⟨y, one_le_y_x, -, rfl⟩ := (matrix_left_inverse _ fun f u => mem_ideal_iff_eval_vanishes.2 fun y v => mem_ideal_iff_eval_vanishes.1 u y ((separation_iff_pointwise.1 o.1).1 v)).1 x u ⟨T, t, by
      simpa only [map_prod, eval_X] using w⟩
    obtain ⟨q, q_bracket_bound, -, ev_negation_identity⟩ := h.ex o.1 s (hW.le one_le_y_x)
    rw [show proportional_entries_from tiling_type c' y = proportional_entries_from tiling_type c' (J q) from funext (theta_series_lie_algebra.C.proportional_ratios ev_negation_identity c')] at v ⊢
    exact ⟨q, ⟨q_bracket_bound, (scaling_factor_existence q q_bracket_bound.1 v).1⟩, (scaling_factor_existence q q_bracket_bound.1 v).2.symm⟩
  · obtain ⟨n, F, f1, f2⟩ := theta_series_lie_algebra.C.homogeneous_decomposition_ratio f c
    refine (f2 _).1 (z n F f1 fun q u => (h.subset_of_z (hyp X Θ f1) ((o.2.2 _ _ (h.prime_element_implies_membership (hyp X Θ f1)) (hyp X' tiling_type hc) fun w v =>
      or_iff_not_imp_right.2 fun x => ?_).resolve_right fun x => n0 (x w_is_grade_zero).2) u).2) c0
    obtain ⟨t, ⟨t1, -⟩, t2, sum_bounded_by_next_growth⟩ := h.ex o.1 s v
    obtain ⟨r1, r2⟩ := nz t t1 fun e => x ⟨(s v).1, (trivial_parameters hc sum_bounded_by_next_growth).2 e⟩
    exact ⟨(s v).1, t, ⟨t1, (f2 _).2 fun _ => (congrArg (eval · f) (scaling_factor_existence t t1 r2).2).symm.trans
      (y _ (fun P u => mem_ideal_iff_eval_vanishes.1 u _ t2 r1) r2)⟩, sum_bounded_by_next_growth⟩)⟩
theorem transfer_structure_embedding_tower_proportionality.is_in (o : is_irreducible_component_irreducible_component_dimension_3 X' (theta_specialization tiling_type) W) (s : W ⊆ up X' tiling_type J X) : is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization Θ) (downward_map X Θ J W) :=
  ⟨h.is_prime G bounded_of_succ o s, let ⟨_, m⟩ := o.2.1; (h.ex o.1 s m).imp fun _ u => u.1, fun _ _ y z t =>
    (o.2.2 _ _ (h.prime_element_implies_membership y) (h.prime_element_implies_membership z) fun _ m => let ⟨p, u, _, v⟩ := h.ex o.1 s m
      (t u).imp (fun k => ⟨(s m).1, p, k, v⟩) fun k => ⟨(s m).1, p, k, v⟩).imp (h.subset_of_z y) (h.subset_of_z z)⟩
theorem transfer_structure_embedding_tower_proportionality.dim_preserved_by (o : is_irreducible_component_irreducible_component_dimension_3 X' (theta_specialization tiling_type) W) (s : W ⊆ up X' tiling_type J X) : dim X (theta_specialization Θ) (downward_map X Θ J W) = dim X' (theta_specialization tiling_type) W := by
  obtain ⟨-, -, degree_triple, -, triple_product_cubic_bound⟩ := G.f.height_bound_implies_2 _ _ _ (G.f.dimension_equals_height _ _ _ _ _ h.monomial_to_poly.choose_spec).1
  obtain ⟨m1, double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation, transfer_integral_closure⟩ := G.f.height_bound_implies_2 _ _ _ (G.f.dimension_equals_height _ _ _ _ _ h.h_exists_13.choose_spec).1
  have mono : ∀ {Y Y' : Set A'}, Y ⊆ Y' → downward_map X Θ J Y ⊆ downward_map X Θ J Y' := fun t _ ⟨a, p, b, e, m⟩ => ⟨a, p, b, e, t m⟩
  have le : ∀ n W, is_irreducible_component_irreducible_component_dimension_3 X' (theta_specialization tiling_type) W → W ⊆ up X' tiling_type J X → n ∈ irreducible_chain_indices X (theta_specialization Θ) (downward_map X Θ J W) → n ≤ dim X' (theta_specialization tiling_type) W := by
    intro n
    induction n with
    | zero => exact fun _ _ _ _ => Nat.zero_le _
    | succ n ih =>
      rintro W o s ⟨c, c1, c2⟩
      obtain ⟨v, t⟩ := c2 (Fin.last n).castSucc
      obtain ⟨f, e⟩ := double_poly_map _ (m1 _ _ o.1 (h.prime_element_implies_membership v.1))
      obtain ⟨_, ⟨Y, ⟨⟨one_le_y_x, y2⟩, -⟩, rfl⟩, y⟩ := (degree_triple _ (f.image (downward_map X Θ J)) (forall_mem_image.2 fun Y y =>
        h.is_prime G bounded_of_succ y.1.1 fun w m => s (y.1.2 m).1)).2 _ v fun q m => by
          obtain ⟨a, p, b, k, l⟩ := t m
          obtain ⟨Y, y, u⟩ := e.le ⟨l, h.mem b, p, membership_propagation v.1 m b (frac_ring_poly_relation_is_symmetric k), complex_vector_self_inner _⟩
          exact ⟨_, ⟨Y, y, rfl⟩, a, p, b, k, u⟩
      refine (ih Y one_le_y_x (fun w m => s (y2 m).1) ⟨fun i => c i.castSucc, c1.comp Fin.strictMono_castSucc, fun i =>
        ⟨(c2 _).1, Subset.trans (c1.monotone (Fin.castSucc_le_castSucc_iff.2 i.le_last)) y⟩⟩).trans_lt ((transfer_integral_closure Y one_le_y_x).2 W o
        ⟨fun w m => (y2 m).1, fun k => (c1 (Fin.castSucc_lt_last _)).2 ((c2 _).2.trans (h.subset_of_z v.1 fun w m => (y2 (k m)).2))⟩)
  refine le_antisymm (le _ W o s (triple_product_cubic_bound _ (h.is_in G bounded_of_succ o s)).1.1) ((triple_product_cubic_bound _ (h.is_in G bounded_of_succ o s)).1.2 ?_)
  obtain ⟨c, c1, c2⟩ := (transfer_integral_closure W o).1.1
  refine ⟨fun i => downward_map X Θ J (c i), fun i k l => ⟨mono (c1 l).1, fun t => ?_⟩, fun i =>
    ⟨h.is_in G bounded_of_succ (c2 i).1 ((c2 i).2.trans s), mono (c2 i).2⟩⟩
  obtain ⟨𝒞, f, a, b⟩ := h.fin _ (c2 i).1.1
  obtain ⟨Y, y, u⟩ := (ad_J_is_idempotent_cubed 𝒞 f fun Y u => (a Y u).1).2 _ (c2 k).1 fun w m => by
    obtain ⟨p, u, -, v⟩ := h.ex (c2 k).1.1 ((c2 k).2.trans s) m
    obtain ⟨Y, y, z⟩ := (b p u.1).1 (t u)
    exact ⟨Y, y, membership_propagation (a Y y).1 z (s ((c2 k).2 m)).1 v⟩
  exact ((transfer_integral_closure _ (c2 i).1).2 _ (c2 k).1 (c1 l)).not_ge ((galois_division_valuation _ _ u).trans_eq (a Y y).2)
end diophantine_approximation_bounds_7.T
