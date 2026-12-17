import Proofs.subvariety_filtration
import Proofs.homogeneous_integrality_transfer
import Proofs.homogeneous_eval_ideal
import Proofs.transcendence_degree_bounds_9
import Proofs.aeval_filtered_submodule_bound
import Proofs.transcendence_degree_derivations
import Proofs.algebraic_closure_adjoin_2
import Proofs.specialization_coordinate_relation

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.U.homogenize_polynomial_ideal
open matrix_quadratic_form_bounds MvPolynomial Finset transcendence_degree_and_diophantine_approximation.bounded_degree_submodule_graded_submodule_complex_bounds
open roth_type_height_bounds (specialized_dimension)

variable {A κ L : Type} [Fintype κ] {Y : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} [Field L] [Algebra ℂ L] {n : ℕ}

omit [Fintype κ] in
theorem loc_scale {Q : MvPolynomial κ ℂ} {k : ℕ} (hQ : Q.IsHomogeneous k) {y : κ → L} {u : L} (hu : u ≠ 0) :
    aeval (fun c => y c / u) Q = 0 ↔ aeval y Q = 0 := by
  simp only [div_eq_inv_mul]
  rw [approximation_growth_bounds.X.homogeneous_ideal_kernel_containment hQ, mul_eq_zero_iff_left (pow_ne_zero _ (inv_ne_zero hu))]

omit [Fintype κ] in
theorem homogeneous_vanishing_in_ideal_homogenize_polynomial_ideal {Q : MvPolynomial κ ℂ} {k : ℕ} (hQ : Q.IsHomogeneous k) (c₀ : κ) {W : Set A}
    (h : ∀ τ ∈ W, eval (θ τ) Q = 0) : Q ∈ F.regular_add_scalar θ c₀ W := by
  rintro _ ⟨τ, hτ, rfl⟩
  exact (loc_scale hQ hτ.2).2 (h τ hτ.1)

omit [Fintype κ] in
theorem vanishing_transfer_implies_subset {V W : Set A} (hV : F.ring_like_structure_on_relation Y (F.G_composition θ) V) (hW : F.ring_like_structure_on_relation Y (F.G_composition θ) W) (h : ∀ (Q : MvPolynomial κ ℂ) k,
    Q.IsHomogeneous k → (∀ τ ∈ V, eval (θ τ) Q = 0) → ∀ τ ∈ W, eval (θ τ) Q = 0) : W ⊆ V := by
  obtain ⟨T, h1, rfl⟩ := hV
  obtain ⟨T', -, rfl⟩ := hW
  refine fun τ hτ => ⟨hτ.1, fun f hf => ?_⟩
  obtain ⟨k, P, a, -, rfl⟩ := h1 hf
  exact h P k a (fun τ' b => b.2 _ hf) τ hτ

def cons_one_prefix (c₀ : κ) (f : MvPolynomial κ ℂ) : MvPolynomial κ ℂ :=
  ∑ k ∈ range (f.totalDegree + 1), X c₀ ^ (f.totalDegree + 1 - k) * homogeneousComponent k f

omit [Fintype κ] in
theorem homogenize_is_homogeneous_homogenize_polynomial_ideal (c₀ : κ) (f : MvPolynomial κ ℂ) : (cons_one_prefix c₀ f).IsHomogeneous (f.totalDegree + 1) :=
  IsHomogeneous.sum _ _ _ fun k hk => by
    have := (isHomogeneous_X_pow (R := ℂ) c₀ (f.totalDegree + 1 - k)).mul (homogeneousComponent_isHomogeneous k f)
    rwa [Nat.sub_add_cancel (mem_range.1 hk).le] at this

omit [Fintype κ] in
theorem homogenize_eval_equiv {c₀ : κ} (f : MvPolynomial κ ℂ) {y : κ → L} (h : y c₀ ≠ 0) :
    aeval y (cons_one_prefix c₀ f) = 0 ↔ aeval (fun c => y c / y c₀) f = 0 := by
  rw [← loc_scale (homogenize_is_homogeneous_homogenize_polynomial_ideal c₀ f) h, cons_one_prefix, map_sum]
  simp only [map_mul, map_pow, aeval_X, div_self h, one_pow, one_mul]
  rw [← map_sum, sum_homogeneousComponent]

omit [Fintype κ] in
theorem homogenize_vanishes_on_set {c₀ : κ} {f : MvPolynomial κ ℂ} (h : f ∈ F.regular_add_scalar θ c₀ Y) : ∀ τ ∈ Y, eval (θ τ) (cons_one_prefix c₀ f) = 0 := fun τ hτ => by
  by_cases u : θ τ c₀ = 0
  · rw [cons_one_prefix, map_sum]
    exact sum_eq_zero fun k hk => by
      rw [map_mul, map_pow, eval_X, u, zero_pow (Nat.sub_ne_zero_of_lt (mem_range.1 hk)), zero_mul]
  · exact (homogenize_eval_equiv f u).2 (h _ ⟨τ, ⟨hτ, u⟩, rfl⟩)

omit [Fintype κ] in
theorem product_of_variables_homogeneous (T : Finset κ) : (∏ i ∈ T, X i : MvPolynomial κ ℂ).IsHomogeneous (∑ _i ∈ T, 1) :=
  IsHomogeneous.prod _ _ _ fun i _ => isHomogeneous_X ℂ i

theorem fin2_decompose (fx : lie_algebra_slice_axioms_bundle) (hM : F.cone_data_transcendence_cone_existence Y θ 𝒯) {y : κ → L} {c₀ : κ} {T : Finset κ} (h0 : y c₀ ≠ 0) (hT : T ∈ 𝒯)
    (h1 : aeval y (∏ i ∈ T, X i : MvPolynomial κ ℂ) ≠ 0) {𝓔 : Set (MvPolynomial κ ℂ)}
    (h2 : ∀ x : κ → ℂ, (∀ f ∈ 𝓔, aeval x f = 0) → ∏ i ∈ T, x i ≠ 0 → ∃ τ ∈ Y, θ τ c₀ ≠ 0 ∧ F.ratio_in_field θ c₀ τ = x)
    (h3 : ∀ f ∈ 𝓔, aeval y (cons_one_prefix c₀ f) = 0) : ∃ V, F.is_irreducible_component_irreducible_component_dimension_3 Y (F.G_composition θ) V ∧ specialized_dimension ℂ y ≤ F.dim Y (F.G_composition θ) V + 1 ∧
      ∀ (Q : MvPolynomial κ ℂ) k, Q.IsHomogeneous k → (aeval y Q = 0 ↔ ∀ τ ∈ V, eval (θ τ) Q = 0) := by
  obtain ⟨P, hP, p0⟩ : ∃ P : Ideal (MvPolynomial κ ℂ), (∀ G, G ∈ P ↔ aeval (fun c => y c / y c₀) G = 0) ∧ P.IsPrime :=
    ⟨RingHom.ker (aeval fun c => y c / y c₀), fun _ => Iff.rfl, RingHom.ker_isPrime _⟩
  have p1 : ∏ i ∈ T, X i ∉ P := fun h => h1 ((loc_scale (product_of_variables_homogeneous T) h0).1 ((hP _).1 h))
  obtain ⟨v1, v2⟩ := (((fx.clifford_identities A κ Y θ 𝒯 hM).2 c₀).2 P fun G g => (p0.mem_or_mem (p0.isRadical
    ((vanishingIdeal_zeroLocus_eq_radical (K := ℂ) P).le fun x hx => by
      rw [map_mul]
      refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun u => ?_)
      obtain ⟨τ, a, b, rfl⟩ := h2 x (fun f hf => hx f ((hP f).2 ((homogenize_eval_equiv f h0).1 (h3 f hf)))) (by simpa using u)
      exact g _ ⟨τ, ⟨a, b⟩, rfl⟩))).resolve_left p1).2 p0 ⟨T, hT, p1⟩
  refine ⟨_, v1, ?_, fun Q k hQ => ⟨fun h τ hτ => hτ.2 Q ((hP Q).2 ((loc_scale hQ h0).2 h)) k hQ,
    fun h => (loc_scale hQ h0).1 ((hP Q).1 (v2.le (homogeneous_vanishing_in_ideal_homogenize_polynomial_ideal hQ c₀ h)))⟩⟩
  rw [(fx.dimension_equals_height_2 A κ Y θ 𝒯 hM).2 _ c₀ v1 (by_contra fun u => p0.ne_top ((Ideal.eq_top_iff_one _).2 (v2.le (by
    rintro _ ⟨τ, hτ, rfl⟩
    exact absurd ⟨τ, hτ⟩ u)))), v2]
  obtain ⟨I, -, choice_I2_lower_bound, choice_alpha_exponential_bound⟩ := transcendence_approximation_main.R.integrality_gluing (k := ℂ) fun c => y c / y c₀
  have a1 : I.card ≤ F.prod_measurable P := ((fx.smoothness_lifted κ P p0).1 _).2 ⟨fun j => I.equivFin.symm j, fun R h => by
    have := (hP _).1 h
    rw [aeval_rename] at this
    exact (choice_I2_lower_bound.comp _ I.equivFin.symm.injective).eq_zero_of_aeval_eq_zero R this⟩
  refine (trans_degree_bound_by_spanning y (fun o : Option I => o.elim (y c₀) fun i => y i / y c₀) fun c => ?_).trans (by simpa using a1)
  rw [← div_mul_cancel₀ (y c) h0]
  exact mul_mem (monotone_algebraic_closure_adjoin (Set.range_subset_iff.2 fun i => subset_algebraic_closure_adjoin _ (by exact ⟨some i, rfl⟩)) (mem_algebraic_closure_adjoin_iff.2 (choice_alpha_exponential_bound c)))
    (subset_algebraic_closure_adjoin _ ⟨none, rfl⟩)

theorem prime_ideal_dim_bound {q : Ideal (MvPolynomial (Fin n) ℂ)} {x : Fin n → L} (h : q.IsPrime) (hq : ∀ G, aeval x G = 0 ↔ G ∈ q) :
    ideal_geometry_conjectures.ideal_transcendence_degree q ≤ specialized_dimension ℂ x := by
  obtain ⟨S, _, g, g1, g2⟩ := ideal_geometry_conjectures.Z.polynomial_specialization.prime_ideal_transcendence_basis q
  have := Fintype.ofFinite S
  rw [← g1, Nat.card_eq_fintype_card]
  refine independent_subset_lower_bound_trans_degree x g (algebraicIndependent_iff.2 fun G z => g2.eq_zero_of_aeval_eq_zero G ?_)
  have h := comp_aeval_apply X (Ideal.Quotient.mkₐ ℂ q) (rename g G)
  rw [aeval_X_left_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2
    ((hq _).1 ((aeval_rename g x G).trans z)), aeval_rename] at h
  exact h.symm

def compatibility_condition_extension_data_boundedness (θ : A → κ → ℂ) (e : κ ≃ Fin n) (q : Ideal (MvPolynomial (Fin n) ℂ)) (W : Set A) : Prop :=
  ∀ (Q : MvPolynomial κ ℂ) k, Q.IsHomogeneous k → (rename e Q ∈ q ↔ ∀ τ ∈ W, eval (θ τ) Q = 0)
def Hom (q : Ideal (MvPolynomial (Fin n) ℂ)) : Prop := ∀ G ∈ q, ∀ k, homogeneousComponent k G ∈ q

theorem span_set (fx : lie_algebra_slice_axioms_bundle) (hM : F.cone_data_transcendence_cone_existence Y θ 𝒯) (e : κ ≃ Fin n) {W : Set A} (hW : F.is_irreducible_component_irreducible_component_dimension_3 Y (F.G_composition θ) W) :
    ∃ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime ∧ Hom q ∧ compatibility_condition_extension_data_boundedness θ e q W := by
  obtain ⟨τ, hτ⟩ := hW.2.1
  obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (hM.ne τ (by obtain ⟨T, -, rfl⟩ := hW.1; exact hτ.1))
  obtain ⟨p0, p1, -⟩ := ((fx.clifford_identities A κ Y θ 𝒯 hM).2 c₀).1 W hW ⟨τ, hτ, h0⟩
  obtain ⟨B, _, _, z, hz⟩ := transcendence_approximation_main.R.prime_ideal_realization_algebraic_independence_transcendence (F.regular_add_scalar θ c₀ W)
  have h : ∀ (Q : MvPolynomial (Fin n) ℂ) k, Q.IsHomogeneous k → (aeval (fun i => Polynomial.X *
      Polynomial.C ((z ∘ e.symm) i)) Q = 0 ↔ aeval (z ∘ e.symm) Q = 0) := fun Q k hQ => by
    rw [approximation_growth_bounds.X.aeval_homogeneous_X_substitution hQ, mul_eq_zero_iff_left (pow_ne_zero _ Polynomial.X_ne_zero), Polynomial.C_eq_zero]
  refine ⟨RingHom.ker (aeval fun i => Polynomial.X * Polynomial.C ((z ∘ e.symm) i)), RingHom.ker_isPrime _,
    fun G g k => (h _ k (homogeneousComponent_isHomogeneous k G)).2 (approximation_growth_bounds.X.homogeneous_component_vanishes_under_X_eval g k), fun Q k hQ =>
      (h _ k hQ.rename_isHomogeneous).trans ?_⟩
  rw [aeval_rename, Function.comp_assoc, e.symm_comp_self, Function.comp_id, hz]
  exact ⟨fun u τ' v => (p1.ge v).2 Q u k hQ, homogeneous_vanishing_in_ideal_homogenize_polynomial_ideal hQ c₀⟩

def nonvanishing_product_condition (θ : A → κ → ℂ) (w : ℕ) (ω : ℝ) (W : Set A) : Prop :=
  ∀ c : Fin (w + 2) → κ, ∃ (e : ℕ) (P : MvPolynomial (Fin (w + 2)) ℂ), (e : ℝ) ≤ ω ∧ P ≠ 0 ∧ complex_structure_matrix Set.univ e P ∧
    ∀ τ ∈ W, eval (θ τ ∘ c) P = 0
def bezout_coprime_data (Y : Set A) (θ : A → κ → ℂ) (𝒯 : Finset (Finset κ)) (b : ℕ) : Prop :=
  ∀ c₀, ∃ 𝓔 : Set (MvPolynomial κ ℂ), (∀ f ∈ 𝓔, f.totalDegree ≤ b ∧ f ∈ F.regular_add_scalar θ c₀ Y) ∧ ∀ T ∈ 𝒯,
    ∀ x : κ → ℂ, (∀ f ∈ 𝓔, aeval x f = 0) → ∏ i ∈ T, x i ≠ 0 → ∃ τ ∈ Y, θ τ c₀ ≠ 0 ∧ F.ratio_in_field θ c₀ τ = x

theorem pair_index_to_nat (fx : lie_algebra_slice_axioms_bundle) (hM : F.cone_data_transcendence_cone_existence Y θ 𝒯) {b d : ℕ} (hE : bezout_coprime_data Y θ 𝒯 b) (hb : b + 1 ≤ d) (e : κ ≃ Fin n) {K : Set ℂ}
    {p q₀ : Ideal (MvPolynomial (Fin n) ℂ)} (hp : p.IsPrime) (hd : transcendence_approximation_main.sparse_generator_exists K d p) {W₀ : Set A} {τ : A} (t1 : τ ∈ W₀)
    (t2 : τ ∈ Y) (l : p ≤ q₀) (h0 : compatibility_condition_extension_data_boundedness θ e q₀ W₀) :
    (∃ G ∉ p, G.totalDegree ≤ d ∧ ∀ q, ∀ W ⊆ Y, Hom q → compatibility_condition_extension_data_boundedness θ e q W → p ≤ q → G ∈ q) ∨
      ∃ V, F.is_irreducible_component_irreducible_component_dimension_3 Y (F.G_composition θ) V ∧ compatibility_condition_extension_data_boundedness θ e p V ∧ nonvanishing_product_condition θ (F.dim Y (F.G_composition θ) V) d V := by
  classical
  refine or_iff_not_imp_left.2 fun no => ?_
  obtain ⟨B, _, _, x, hx⟩ := transcendence_approximation_main.R.prime_ideal_realization_algebraic_independence_transcendence p
  have hy : ∀ Q : MvPolynomial κ ℂ, aeval (x ∘ e) Q = 0 ↔ rename e Q ∈ p := fun Q => by rw [← aeval_rename, hx]
  obtain ⟨c₀, c1⟩ := Function.ne_iff.1 (hM.ne τ t2)
  obtain ⟨T, T1, iterated_tower_bounds⟩ := hM.chi_extended τ t2
  obtain ⟨𝓔, e1, e2⟩ := hE c₀
  obtain ⟨V, v1, v2, v3⟩ := fin2_decompose fx hM (y := x ∘ e) (c₀ := c₀) (fun u => c1 ((eval_X c₀).symm.trans
      ((h0 _ 1 (isHomogeneous_X ℂ c₀)).1 (l ((hy _).1 ((aeval_X _ _).trans u))) τ t1))) T1
    (fun u => iterated_tower_bounds (by simpa using (h0 _ _ (product_of_variables_homogeneous T)).1 (l ((hy _).1 u)) τ t1)) (e2 T T1) fun f hf => (hy _).2
      (by_contra fun u => no ⟨_, u, (totalDegree_rename_le _ _).trans ((homogenize_is_homogeneous_homogenize_polynomial_ideal c₀ f).totalDegree_le.trans
        ((Nat.succ_le_succ (e1 f hf).1).trans hb)), fun q W a _ h _ => (h _ _ (homogenize_is_homogeneous_homogenize_polynomial_ideal c₀ f)).2
          fun τ' v => homogenize_vanishes_on_set (e1 f hf).2 τ' (a v)⟩)
  have bound_g_by_beta_J := (prime_ideal_dim_bound hp hx).trans ((transcendence_approximation_main.R.trans_deg_monotone_in_span (g := x ∘ e) fun i =>
    subset_algebraic_closure_adjoin _ ⟨e.symm i, congrArg x (e.apply_symm_apply i)⟩).trans v2)
  refine ⟨V, v1, fun Q k hQ => (hy Q).symm.trans (v3 Q k hQ), fun c => ?_⟩
  by_cases inj : Function.Injective c
  · have choice_alpha_exponential_bound := e.injective.comp inj
    obtain ⟨S, s1, s2⟩ := exists_subset_card_eq (s := univ.image (e ∘ c)) (n := ideal_geometry_conjectures.ideal_transcendence_degree p + 1) (by
      rw [card_image_of_injective _ choice_alpha_exponential_bound, card_fin]; omega)
    obtain ⟨G, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, -⟩ := hd S s2
    obtain ⟨P, rfl⟩ := exists_rename_eq_of_vars_subset_range G _ choice_alpha_exponential_bound fun i hi => by simpa using s1 (analytic_zeta_polynomial_dependence_result hi)
    obtain ⟨k, nat_index_eq, pair_two_eq_add⟩ := approximation_growth_bounds.X.nonzero_additive_map_some_homogeneous_component (AddMonoidHom.id _) g2
    have pair_three_eq_mul := homogeneousComponent_isHomogeneous k P
    have pair_four_eq_neg := homogeneousComponent_isHomogeneous k (rename (e ∘ c) P)
    have pair_five_eq_inv : homogeneousComponent k (rename (e ∘ c) P) ∈ p := by_contra fun u =>
      no ⟨_, u, pair_four_eq_neg.totalDegree_le.trans (nat_index_eq.trans eta2_over_eta3_cubed), fun q W _ a _ h => a _ (h g1) k⟩
    replace pair_two_eq_add : homogeneousComponent k (rename (e ∘ c) P) ≠ 0 := pair_two_eq_add
    replace nat_index_eq : k ≤ (rename (e ∘ c) P).totalDegree := nat_index_eq
    rw [← rename_homogeneousComponent] at pair_two_eq_add
    rw [← rename_homogeneousComponent, ← rename_rename] at pair_five_eq_inv
    refine ⟨d, _, le_rfl, fun u => pair_two_eq_add (by rw [u, map_zero]), ⟨⟨k, nat_index_eq.trans eta2_over_eta3_cubed, pair_three_eq_mul⟩, fun _ => trivial⟩, fun τ' v => ?_⟩
    rw [← eval_rename]
    exact (v3 _ k pair_three_eq_mul.rename_isHomogeneous).1 ((hy _).2 pair_five_eq_inv) τ' v
  · obtain ⟨i, j, u, ne⟩ := Function.not_injective_iff.1 inj
    exact ⟨d, X i - X j, le_rfl, sub_ne_zero.2 (X_injective.ne ne), ⟨⟨1, by omega,
      (isHomogeneous_X ℂ i).sub (isHomogeneous_X ℂ j)⟩, fun _ => trivial⟩, fun τ' _ => by simp [u]⟩

omit [Fintype κ] in
theorem le_of_log_le_log {e : κ ≃ Fin n} {p q : Ideal (MvPolynomial (Fin n) ℂ)} {W : Set A} (h : Hom q) (h1 : compatibility_condition_extension_data_boundedness θ e q W)
    (h2 : compatibility_condition_extension_data_boundedness θ e p W) : q ≤ p := fun G g => by
  rw [← sum_homogeneousComponent G]
  refine sum_mem fun k _ => ?_
  have a := (homogeneousComponent_isHomogeneous k G).rename_isHomogeneous (f := e.symm)
  have b := (h2 _ k a).trans (h1 _ k a).symm
  rw [rename_rename, e.self_comp_symm, rename_id_apply] at b
  exact b.2 (h G g k)

theorem homogeneous_ideal_generation {g M b : ℕ} (hq : ∀ T, T ∈ all_valid_partitions_finset g M ↔ number_theoretic_transfer.covering_set_property T) (h : polynomial_vanishing_implies_solution g M b) : bezout_coprime_data (symm_implies g) (rational_theta_series M) (all_valid_partitions_finset g M) b := by
  intro c₀
  obtain ⟨𝓔, h1, h2, h3⟩ := h c₀
  generalize ex (1 / (8 * M ^ 2)) = ζ at h2 h3
  have dg : ∀ f ∈ 𝓔, f.totalDegree ≤ b := fun f hf =>
    (Finset.sup_mono (support_map_of_injective f (RingHom.injective_int (algebraMap ℤ ℂ))).ge).trans
      (bounded_set_by_valuation.total_degree_from_growth_bound (P := map (algebraMap ℤ ℂ) f) fun t ρ u v => by rw [eval_map, ← aeval_def]; exact h1 f hf t ρ u v)
  have ev : ∀ (x : extended_index_type_sieve_bilinear_intersection_axioms g M → ℂ) (f : MvPolynomial (Option (extended_index_type_sieve_bilinear_intersection_axioms g M)) ℤ), aeval x (aeval (fun o : Option (extended_index_type_sieve_bilinear_intersection_axioms g M) =>
      (o.elim (C ζ) X : MvPolynomial (extended_index_type_sieve_bilinear_intersection_axioms g M) ℂ)) f) = aeval (fun o : Option (extended_index_type_sieve_bilinear_intersection_axioms g M) => o.elim ζ x) f := fun x f =>
    (comp_aeval_apply _ (aeval x : MvPolynomial (extended_index_type_sieve_bilinear_intersection_axioms g M) ℂ →ₐ[ℂ] ℂ).toRingHom.toIntAlgHom f).trans
      (congrArg (aeval · f) (_root_.funext fun o => by cases o <;> simp))
  refine ⟨aeval (fun o : Option (extended_index_type_sieve_bilinear_intersection_axioms g M) => (o.elim (C ζ) X : MvPolynomial (extended_index_type_sieve_bilinear_intersection_axioms g M) ℂ)) '' 𝓔,
    Set.forall_mem_image.2 fun f hf => ⟨le_trans ?_ (dg f hf), ?_⟩, fun T hT x a b =>
      h3 x (fun f hf => (ev x f).symm.trans (a _ ⟨f, hf, rfl⟩)) ⟨T, (hq T).1 hT, prod_ne_zero_iff.1 b⟩⟩
  · conv_lhs => rw [f.as_sum, map_sum]
    refine totalDegree_finsetSum_le fun m hm => le_trans ?_ (le_totalDegree hm)
    rw [aeval_monomial, ← Algebra.smul_def]
    refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans (sum_le_sum fun i _ =>
      (totalDegree_pow _ _).trans ?_))
    cases i <;> simp
  · rintro _ ⟨τ, hτ, rfl⟩
    exact (ev _ f).trans (h2 τ hτ.1 hτ.2 f hf)

theorem le_of_le_default {b x : ℕ} {f : ℕ → ℕ} (hb : growth_param_conditions b) (hn : n ≤ b) (f1 : Monotone f) (f2 : ∀ x, x ≤ f x) (hx : b ≤ x) :
    ((fun e => f e ^ 2 ^ (n + 5))^[n + 1] x) ^ (n + 1) ^ 2 ≤ (fun e => E 1 (f e))^[b + 2] x := by
  have m := Function.monotone_iterate_of_id_le (f := fun e => E 1 (f e)) fun e => (f2 e).trans (E_geq_R_monotone_lower_bound 1 _)
  have h0 : ∀ k, b ≤ f ((fun e => E 1 (f e))^[k] x) := fun k => hx.trans ((m (Nat.zero_le k) x).trans (f2 _))
  have h : ∀ k, (fun e => f e ^ 2 ^ (n + 5))^[k] x ≤ (fun e => E 1 (f e))^[k] x := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact le_one_of_le_enum (hb.mono (h0 k)) (Le.mono (j := 5) (Le.pow (Le.le_of_le_R (f1 ih)) (Le.pow (j := 1) Le.le_of_le_default
        (Le.add (Le.le_of_le_R (hn.trans (h0 k))) Le.le_of_le_default))))
  rw [Function.iterate_succ_apply' _ (b + 1)]
  exact le_one_of_le_enum (hb.mono (h0 _)) (Le.mono (j := 5) (Le.pow (Le.le_of_le_R ((h _).trans ((m (Nat.succ_le_succ hn) x).trans (f2 _))))
    (Le.pow (j := 1) (Le.add (Le.le_of_le_R (hn.trans (h0 _))) Le.le_of_le_default) Le.le_of_le_default)))

theorem main_result_from_characterization (hq : ∀ g M, 0 < M → ∀ T, T ∈ all_valid_partitions_finset g M ↔ number_theoretic_transfer.covering_set_property T) (fx : lie_algebra_slice_axioms_bundle) : homogenize_polynomial_ideal := by
  rintro g M b f lv eq hb hm f1 f2 conditional_select δ V ⟨𝒢, g1, hV⟩
  have hM := fx.exists_reduction g M _ lv.1
  have hE := homogeneous_ideal_generation (hq g M lv.1.1) eq
  obtain ⟨n, hn, ⟨e⟩⟩ : ∃ n ≤ b, Nonempty (extended_index_type_sieve_bilinear_intersection_axioms g M ≃ Fin n) :=
    ⟨_, le_trans (by simp [two_mul]) hm, ⟨Fintype.equivFin _⟩⟩
  have u := le_of_le_default hb hn f1 f2 (show b ≤ δ + b + 1 by omega)
  have index_three : 65536 ≤ b := hb
  have sY : ∀ W, minimal_prime_with_measure M V W → W ⊆ symm_implies g := fun W h τ t => (hV.le (h.2.1 t)).1
  choose! q field_extension_valuation_closure existence_of_t_and_pi ev_negation_identity using fun W (h : minimal_prime_with_measure M V W) => span_set fx hM e h.1
  have one : ∀ {d p} G, G ∉ p → G.totalDegree ≤ f d → 1 ≤ d → (∀ W, minimal_prime_with_measure M V W → p < q W → G ∈ q W) →
      ∃ Fs : Finset (MvPolynomial (Fin n) ℂ), Fs.card ≤ f d ∧ (∀ F ∈ Fs, transcendence_approximation_main.is_pull_family ((⊤ : IntermediateField ℚ ℂ) : Set ℂ) (f d)
        univ F ∧ F ∉ p) ∧ ∀ r ∈ q '' {W | minimal_prime_with_measure M V W}, p < r → ∃ F ∈ Fs, F ∈ r := fun {d p} G a1 a2 a3 a_le_t_minus_invR_times_J_with_Q =>
    ⟨{G}, (card_singleton G).trans_le (a3.trans (f2 d)), fun F hF => by
      rw [mem_singleton.1 hF]
      exact ⟨⟨fun h => a1 (h ▸ p.zero_mem), a2, subset_univ _, fun _ => IntermediateField.mem_top⟩, a1⟩,
      Set.forall_mem_image.2 fun W h l => ⟨G, mem_singleton_self G, a_le_t_minus_invR_times_J_with_Q W h l⟩⟩
  obtain ⟨t1, t2, bound_on_bind_one_pow_height_bound_parameters⟩ := transcendence_approximation_main.ideal_decomposition_implies_prime_chain_bound (transcendence_approximation_main.implication_chain_2 transcendence_approximation_main.approximate_derivation_structure transcendence_approximation_main.comm_square_over_spec) n (δ + b + 1) ⊤ f
    (q '' {W | minimal_prime_with_measure M V W}) (by omega) (by omega) f1 f2 (Set.forall_mem_image.2 field_extension_valuation_closure) fun d p hd hp hR => by
      by_cases ex : ∃ W, minimal_prime_with_measure M V W ∧ p < q W
      swap
      · exact ⟨∅, Nat.zero_le _, fun _ h => absurd h (notMem_empty _),
          Set.forall_mem_image.2 fun W h l => absurd ⟨W, h, l⟩ ex⟩
      obtain ⟨W₀, period_matrix_col0, period_matrix_col1⟩ := ex
      obtain ⟨τ, hτ⟩ := period_matrix_col0.1.2.1
      obtain ⟨G, a1, a2, a3⟩ | ⟨V', v1, v2, v3⟩ := pair_index_to_nat fx hM hE (show b + 1 ≤ d by omega) e hp hR hτ (sY _ period_matrix_col0 hτ) period_matrix_col1.le
        (ev_negation_identity _ period_matrix_col0)
      · exact one G a1 (a2.trans (f2 d)) (by omega) fun W h l => a3 _ W (sY W h) (existence_of_t_and_pi W h) (ev_negation_identity W h) l.le
      by_cases c : ∀ P ∈ 𝒢, rename e P ∈ p
      · obtain ⟨Θ, ⟨⟨k, nat_index_eq, pair_two_eq_add⟩, -⟩, ⟨σ, s1, s2⟩, main_theorem_chain_2_main_implication_chains⟩ := conditional_select d V' v1 v3
        refine one (rename e Θ) (fun h => s2 ((v2 Θ k pair_two_eq_add).1 h σ s1)) ((totalDegree_rename_le _ _).trans
          (pair_two_eq_add.totalDegree_le.trans nat_index_eq)) (by omega) fun W h l => (ev_negation_identity W h Θ k pair_two_eq_add).2 ?_
        have c1 : W ⊆ V' := vanishing_transfer_implies_subset v1.1 h.1.1 fun Q k a b => (ev_negation_identity W h Q k a).1 (l.le ((v2 Q k a).2 b))
        refine main_theorem_chain_2_main_implication_chains W h.1 c1 (h.2.2 V' v1 (c1.ssubset_of_ne fun z => l.not_ge (le_of_log_le_log (existence_of_t_and_pi W h) (ev_negation_identity W h) (z ▸ v2)))
          fun σ s => hV.ge ⟨by obtain ⟨T, -, rfl⟩ := v1.1; exact s.1, fun P a => ?_⟩)
        obtain ⟨⟨k, -, pair_two_eq_add⟩, -⟩ := g1 P a
        exact (v2 P k pair_two_eq_add).1 (c P a) σ s
      · obtain ⟨P, c⟩ := not_forall.1 c
        obtain ⟨a, c⟩ := Classical.not_imp.1 c
        obtain ⟨⟨k, nat_index_eq, pair_two_eq_add⟩, -⟩ := g1 P a
        exact one _ c ((totalDegree_rename_le _ _).trans (pair_two_eq_add.totalDegree_le.trans (le_trans (by omega) (f2 d))))
          (by omega) fun W h _ => (ev_negation_identity W h P k pair_two_eq_add).2 fun σ s => (hV.le (h.2.1 s)).2 P a
  have eq : ∀ {W W' r}, Sub M W → Sub M W' → compatibility_condition_extension_data_boundedness (rational_theta_series M) e r W → compatibility_condition_extension_data_boundedness (rational_theta_series M) e r W' → W = W' := fun a b c d =>
    (vanishing_transfer_implies_subset b.1 a.1 fun Q k h z => (c Q k h).1 ((d Q k h).2 z)).antisymm
      (vanishing_transfer_implies_subset a.1 b.1 fun Q k h z => (d Q k h).1 ((c Q k h).2 z))
  have inj : Set.InjOn q {W | minimal_prime_with_measure M V W} := fun W h W' h' z => eq h.1 h'.1 (ev_negation_identity W h) (z ▸ ev_negation_identity W' h')
  have primrec_snd_unpair : δ + b + 1 ≤ (fun e => E 1 (f e))^[b + 2] (δ + b + 1) :=
    Function.monotone_iterate_of_id_le (f := fun e => E 1 (f e))
    (fun e => (f2 e).trans (E_geq_R_monotone_lower_bound 1 _)) (Nat.zero_le (b + 2)) (δ + b + 1)
  generalize (fun e => E 1 (f e))^[b + 2] (δ + b + 1) = ω at u primrec_snd_unpair ⊢
  refine ⟨t1.of_finite_image inj, (inj.ncard_image.ge.trans t2).trans u, fun W h => ?_⟩
  obtain ⟨τ, hτ⟩ := h.1.2.1
  obtain ⟨G, a1, -, a3⟩ | ⟨V', v1, v2, v3⟩ := pair_index_to_nat fx hM hE (show b + 1 ≤ ω by omega) e (field_extension_valuation_closure W h) (transcendence_approximation_main.R.monotone_property_in_exponent
    ((Nat.le_self_pow (by positivity) _).trans u) (bound_on_bind_one_pow_height_bound_parameters _ ⟨W, h, rfl⟩)) hτ (sY W h hτ) le_rfl (ev_negation_identity W h)
  · exact absurd (a3 _ W (sY W h) (existence_of_t_and_pi W h) (ev_negation_identity W h) le_rfl) a1
  · obtain rfl := eq h.1 v1 (ev_negation_identity W h) v2
    exact v3

end approximation_growth_bounds.U.homogenize_polynomial_ideal
