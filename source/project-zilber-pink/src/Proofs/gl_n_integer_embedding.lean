import Proofs.big_o_asymptotic_bound

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.group_action_analytic_chart_data.Ab
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H
open almost_complex_lattice_automorphic.bounded_lattice_approximation (embedding_mul_vec action_composition_group_action_height_bounds_2 gl_rep_one integral_form_monotone)
open almost_complex_lattice_automorphic.transfer_structure_congruence (commutator_set)
open almost_complex_lattice_automorphic.transfer_structure_congruence.integral_lift_result (mem_annihilator_iff_mul_vec adjoint_commutes_with_coe)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out sub_module_closure_inductive)
open matrix_quadratic_form_bounds.number_theoretic_transfer.G (bound_mono_real norm_bound_identity)
variable {D : data_bundle_almost_complex_lattice_automorphic} {G : Type} [Group G] {ρ : Bool → G →* D.tag_of 3} {𝒯 : Set (Bool → vec_2 D.n ℝ)} {A : Set G}

def real_to_complex (R : Type) [CommRing R] : D.tag_of 3 →* sq_matrix D.n R :=
  (Int.castRingHom R).mapMatrix.toMonoidHom.comp ((Units.coeHom _).comp (D.tag_of 3).subtype)
def exists_skew_eigenspace {R : Type} [CommRing R] (v : sq_matrix D.n R) : Subgroup (D.tag_of 3) where
  carrier := {δ | Commute (real_to_complex R δ) v}
  one_mem' := by change Commute _ _; rw [map_one]; exact Commute.one_left v
  mul_mem' a b := by change Commute _ _; rw [map_mul]; exact Commute.mul_left a b
  inv_mem' {a} h := Commute.units_inv_left (u := (real_to_complex R).toHomUnits a) h
theorem proj_first_component (γ : D.tag_of 3) : int_to_real_matrix γ⁻¹.1.1 * int_to_real_matrix γ.1.1 = 1 := (gl_int_to_matrix_R_inv γ.1).2
theorem inverse_right_mul_eq_one (γ : D.tag_of 3) : int_to_real_matrix γ.1.1 * int_to_real_matrix γ⁻¹.1.1 = 1 := (gl_int_to_matrix_R_inv γ.1).1
theorem action_inverse_compose_id (γ : D.tag_of 3) (x : vec_2 D.n ℝ) : multiplicative_action_instance γ.1 (multiplicative_action_instance γ⁻¹.1 x) = x :=
  (action_composition_group_action_height_bounds_2 _ _ _).symm.trans ((congrArg (multiplicative_action_instance · x) (mul_inv_cancel γ.1)).trans (gl_rep_one x))
theorem ad_commutes_with_integer_embedding (a : vec_2 D.n ℤ) : int_to_real_matrix (ad D.L ℤ a) = ad D.L ℝ (int_to_rat_coe (cast_vec_int_to_rat a)) := by
  rw [ad_real_commutes_with_coe, adjoint_commutes_with_coe]; exact Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
theorem power_ge_self {B : ℝ} (hB : 2 ≤ B) (c : ℕ) : B ≤ B ^ (c + 1) := le_self_pow₀ (by linarith) (by omega)
section
variable (lv : F.theta_abelian_variety_heights)
include lv
theorem gamma_in_level3_implies_L_property (γ : D.tag_of 3) : preserves_structure D.L D.y₀ γ.1 := (((lv D 3).1 _).1 γ.2).1
theorem adjoint_conjugation_formula (γ : D.tag_of 3) (x : vec_2 D.n ℝ) : ad D.L ℝ (multiplicative_action_instance γ.1 x) = int_to_real_matrix γ.1.1 * ad D.L ℝ x * int_to_real_matrix γ⁻¹.1.1 := ad_conjugation_by_int (gamma_in_level3_implies_L_property lv γ) x
theorem norm_equivariance_of_mul (γ δ : D.tag_of 3) (a b : vec_2 D.n ℝ) (y : sq_matrix D.n ℤ) :
    int_to_real_matrix γ.1.1 * diophantine_approx_class (multiplicative_action_instance γ⁻¹.1 a) (multiplicative_action_instance δ⁻¹.1 b) (int_to_real_matrix y) * int_to_real_matrix δ⁻¹.1.1 = diophantine_approx_class a b (int_to_real_matrix (γ.1.1 * y * δ⁻¹.1.1)) := by
  rw [bracket_expand, bracket_expand, adjoint_conjugation_formula lv, adjoint_conjugation_formula lv, inv_inv, inv_inv, cast_mul_2, cast_mul_2]
  linear_combination (norm := noncomm_ring) inverse_right_mul_eq_one γ * ad D.L ℝ a * int_to_real_matrix γ.1.1 * int_to_real_matrix y * int_to_real_matrix δ⁻¹.1.1 -
    int_to_real_matrix γ.1.1 * int_to_real_matrix y * int_to_real_matrix δ⁻¹.1.1 * ad D.L ℝ b * inverse_right_mul_eq_one δ
theorem group_property_b_holds (F : compatible_family_truncated_gauge_approximation ρ 𝒯) {i j Λ} (h : structure_involution_properties (ρ j) (ρ i) Λ) {τ} (m : τ ∈ 𝒯) {y} (hy : y ∈ Λ) (e : diophantine_approx_class (τ j) (τ i) (int_to_real_matrix y) ∈ span_of_integer_set Λ)
    (γ : G) : diophantine_approx_class (τ j) (τ i) (int_to_real_matrix ((ρ j γ).1.1 * y * (ρ i γ)⁻¹.1.1)) ∈ span_of_integer_set Λ := by
  have k := add_mem (F.key i j Λ h _ ((F.mem τ m).2 γ⁻¹) τ m _ (cast_mem_image hy)) e
  rw [bracket_sub_bilinear, map_inv, map_inv] at k
  exact norm_equivariance_of_mul lv (ρ j γ) (ρ i γ) _ _ y ▸ conjugation_preserves_span (h γ) _ k
theorem ad_diff_preserves_span (F : compatible_family_truncated_gauge_approximation ρ 𝒯) {W : nat_le_mul_class D.n} (h : ∀ γ, ∀ a ∈ W, int_vec_to_rat (ρ false γ).1 *ᵥ a ∈ W) {t t'} (ht : t ∈ 𝒯) (ht' : t' ∈ 𝒯)
    {x} (m : x ∈ real_span_lie W) : ad D.L ℝ (t false - t' false) *ᵥ x ∈ real_span_lie W := by
  obtain ⟨k, z, matrix_int_cast, sp⟩ := bounded_lattice_approximation.lattice_spans_rational_subspace W
  have i : structure_involution_properties (ρ false) (ρ false) (ad D.L ℤ '' {a | cast_vec_int_to_rat a ∈ W}) := by
    rintro γ _ ⟨a, q, rfl⟩
    exact ⟨(ρ false γ).1.1 *ᵥ a, show cast_vec_int_to_rat _ ∈ W by rw [embedding_mul_vec]; exact h γ _ q, ad_conjugation_by_int (R := ℤ) (gamma_in_level3_implies_L_property lv _) a⟩
  obtain ⟨u, hu, e⟩ := cast_image_submodule_extension LinearMap.id ((real_span_lie W).map (ad_linear_map_simultaneous_diagonalization_lie D.L ℝ))
    (by rintro _ ⟨a, q, rfl⟩; exact ⟨_, coe_mem_real_span q, (ad_commutes_with_integer_embedding a).symm⟩) _ (F.key false false _ i t ht t' ht' (ad_linear_map_simultaneous_diagonalization_lie D.L ℝ x)
      (Submodule.mem_comap.1 (Submodule.span_le.2 (by
        rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span ⟨_, ⟨z i, matrix_int_cast i, rfl⟩, ad_commutes_with_integer_embedding _⟩) (sp m))))
  exact ad_L_injective_char_zero D.mem (e.trans (ad_antisymmetry_lie_algebra_adjoint_properties _ x).symm) ▸ hu
end

def double_coset_image (σ σ' : G →* D.tag_of 3) (A : Set G) (y : sq_matrix D.n ℤ) : Set (sq_matrix D.n ℤ) :=
  (fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1) '' (Submonoid.closure A : Set G)
theorem stab_closed_under_conjugation_by_group {σ σ' : G →* D.tag_of 3} {y : sq_matrix D.n ℤ} {γ : G} (h : γ ∈ Submonoid.closure A) :
    ∀ z ∈ double_coset_image σ σ' A y, (σ γ).1.1 * z * (σ' γ)⁻¹.1.1 ∈ double_coset_image σ σ' A y := by
  rintro _ ⟨δ, hδ, rfl⟩
  refine ⟨γ * δ, mul_mem h hδ, ?_⟩
  simp only [map_mul, _root_.mul_inv_rev, Subgroup.coe_mul, Units.val_mul, mul_assoc]
theorem y_in_stabilizer_set {σ σ' : G →* D.tag_of 3} {y : sq_matrix D.n ℤ} : y ∈ double_coset_image σ σ' A y := ⟨1, one_mem _, by simp⟩
theorem ext_galois_basis {n c : ℕ} {w : Fin n → G} {o : G → sq_matrix D.n ℤ} (hw : ∀ i, sub_module_closure_inductive A c (w i))
    (sp : ∀ γ ∈ Submonoid.closure A, int_to_real_matrix (o γ) ∈ span_of_integer_set (Set.range (o ∘ w))) :
    Set.range (o ∘ w) ⊆ o '' Submonoid.closure A ∧ span_of_integer_set (Set.range (o ∘ w)) = span_of_integer_set (o '' Submonoid.closure A) :=
  have sub : Set.range (o ∘ w) ⊆ o '' Submonoid.closure A := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨L, -, h1, h2⟩ := hw i
    exact ⟨w i, h2 ▸ list_prod_mem fun a ha => Submonoid.subset_closure (h1 a ha), rfl⟩
  ⟨sub, le_antisymm (Submodule.span_mono (Set.image_mono sub))
    (cast_image_submodule_extension LinearMap.id _ (by rintro _ ⟨γ, h, rfl⟩; exact sp γ h))⟩
theorem bounded_commute_divisibility (scaled_sum_in_span : subvariety_rank_equivalence) (cg : linear_independent_divisibility) (D : data_bundle_almost_complex_lattice_automorphic) : ∃ c : ℕ, ∀ (G : Type) [Group G] (σ σ' : G →* D.tag_of 3) (A : Set G) y (B : ℝ) U τ N v,
    2 ≤ B → shift_le_out B y → approx_condition_A σ A B → approx_condition_A σ' A B → D.compatible_tau_lie U τ → D.projection_structure_step_filtration_projection U N v → (N : ℝ) ≤ B → Stab (diophantine_approx_class τ τ) (double_coset_image σ σ' A y) →
      (∀ z ∈ span_of_integer_set (double_coset_image σ σ' A y), Commute z (int_to_real_matrix v)) ∨
        ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l, (∀ z ∈ double_coset_image σ σ' A y, Commute (gamma_existence_2 l z) (gamma_existence_2 l v)) → l ∣ m := by
  obtain ⟨c₁, scaled_sum_in_span⟩ := scaled_sum_in_span D
  obtain ⟨c₂, cg⟩ := cg D
  refine ⟨(c₁ * (c₁ + 1) + 1) * c₂, fun G _ σ σ' A y B U τ N v hB hy s s' hn hp hN st => ?_⟩
  obtain ⟨b, n, w, -, hw, li, sp⟩ := scaled_sum_in_span G σ σ' A y B hB hy s s'
  obtain ⟨sub, e⟩ := ext_galois_basis hw sp
  have := cg U τ N v n ((fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1) ∘ w) (B ^ (c₁ * (c₁ + 1) + 1)) hn hp (hB.trans (power_ge_self hB _))
    (hN.trans (power_ge_self hB _)) (fun i => bound_mono_real (b c₁ _ (hw i)).1 (by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega))) li (by unfold Stab; rwa [e])
  rw [e, ← pow_mul] at this
  exact this.imp_right fun ⟨m, h1, h2, h3⟩ => ⟨m, h1, h2, fun l hl => h3 l fun i => hl _ (sub ⟨i, rfl⟩)⟩

variable (ρ A) in
def pair_representation_set : Set (D.tag_of 3 × D.tag_of 3) := {p | ∃ j, ∃ a ∈ A, (ρ j a, ρ false a) = p}
variable (ρ A) in
def stabilizer_of_pair_set : Set (sq_matrix D.n ℤ) := double_coset_image (MonoidHom.fst _ _) (MonoidHom.snd _ _) (pair_representation_set ρ A) 1
theorem commute_fst_snd_on_stability (gen : Submonoid.closure A = ⊤) (j : Bool) : structure_involution_properties (ρ j) (ρ false) (stabilizer_of_pair_set ρ A) := fun γ =>
  have : Submonoid.closure A ≤ (Submonoid.closure (pair_representation_set ρ A)).comap ((ρ j).prod (ρ false)) :=
    Submonoid.closure_le.2 fun a ha => Submonoid.subset_closure ⟨j, a, ha, rfl⟩
  stab_closed_under_conjugation_by_group (σ := MonoidHom.fst _ _) (σ' := MonoidHom.snd _ _) (γ := (ρ j γ, ρ false γ)) (this (gen ▸ Submonoid.mem_top γ))
theorem pair_stabilizer_induction {P : sq_matrix D.n ℤ → Prop} (h1 : P 1)
    (h : ∀ j a, ∀ y ∈ stabilizer_of_pair_set ρ A, P y → P ((ρ j a).1.1 * y * (ρ false a)⁻¹.1.1)) : ∀ y ∈ stabilizer_of_pair_set ρ A, P y := by
  rintro _ ⟨p, hp, rfl⟩
  induction hp using Submonoid.closure_induction_left with
  | one => simpa using h1
  | mul_left x hx p hp ih =>
    obtain ⟨j, a, -, rfl⟩ := hx
    have := h j a _ ⟨p, hp, rfl⟩ ih
    simp only [MonoidHom.coe_fst, MonoidHom.coe_snd, Prod.fst_mul, Prod.snd_mul, _root_.mul_inv_rev, Subgroup.coe_mul,
      Units.val_mul, mul_assoc] at this ⊢
    exact this
theorem commute_mod_lift {l : ℕ} {v v' : sq_matrix D.n (ZMod l)} (hl : ∀ γ, real_to_complex _ (ρ true γ * (ρ false γ)⁻¹) * v = v' * real_to_complex _ (ρ true γ * (ρ false γ)⁻¹)) :
    ∀ y ∈ stabilizer_of_pair_set ρ A, Commute (gamma_existence_2 l y) v := by
  obtain rfl : v = v' := by simpa only [map_one, inv_one, mul_one, one_mul] using hl 1
  have d : ∀ j γ, ρ j γ * (ρ false γ)⁻¹ ∈ exists_skew_eigenspace v := by
    rintro (_ | _) γ
    · rw [mul_inv_cancel]; exact one_mem _
    · exact hl γ
  have k := pair_stabilizer_induction (ρ := ρ) (A := A) (P := fun y => ∃ δ : D.tag_of 3, y = δ.1.1 ∧ ∀ α, ρ false α * δ * (ρ false α)⁻¹ ∈ exists_skew_eigenspace v)
    ⟨1, rfl, fun α => by rw [mul_one, mul_inv_cancel]; exact one_mem _⟩ (by
      rintro j a _ - ⟨δ, rfl, ih⟩
      refine ⟨ρ j a * δ * (ρ false a)⁻¹, rfl, fun α => ?_⟩
      have e : ρ false α * (ρ j a * δ * (ρ false a)⁻¹) * (ρ false α)⁻¹ = (ρ j α * (ρ false α)⁻¹)⁻¹ *
          (ρ j (α * a) * (ρ false (α * a))⁻¹) * (ρ false (α * a) * δ * (ρ false (α * a))⁻¹) := by
        simp only [map_mul]; group
      rw [e]
      exact mul_mem (mul_mem (inv_mem (d j α)) (d j (α * a))) (ih (α * a)))
  intro y hy
  obtain ⟨δ, rfl, h⟩ := k y hy
  have := h 1
  rwa [map_one, inv_one, mul_one, one_mul] at this

theorem bounded_order_property_holds : conditional_main_alt := fun lv eq un scaled_sum_in_span cg D => by
  obtain ⟨c, rr⟩ := bounded_commute_divisibility scaled_sum_in_span cg D
  obtain ⟨e, eq⟩ := eq D
  refine ⟨c, fun G _ ρ 𝒯 A B F gen hB s hs U N v hn hp hN sh => ⟨fun upper_bound_x ⟨b, hb⟩ ne => ?_, fun T hT h1 => ?_⟩⟩
  · have st := commute_fst_snd_on_stability (ρ := ρ) gen
    have block_extract_lower_right : Stab (diophantine_approx_class b b) (stabilizer_of_pair_set ρ A) := cast_image_submodule_extension _ _ (pair_stabilizer_induction
      (by rw [cast_one_2, bracket_expand, mul_one, one_mul, sub_self]; exact zero_mem _) fun j a y hy ih => group_property_b_holds lv F (st j) hb hy ih a)
    refine (rr _ _ _ (pair_representation_set ρ A) 1 B U _ N v hB (bound_mono_real norm_bound_identity (by linarith)) (by rintro _ ⟨_ | _, a, h, rfl⟩; exacts [sh a h, upper_bound_x a h])
      (by rintro _ ⟨j, a, h, rfl⟩; exact sh a h) hn hp hN fun y hy => bracket_sub_bilinear _ _ b b y ▸
        add_mem (F.key false false _ (st false) s hs _ hb y hy) (block_extract_lower_right y hy)).imp
      (fun h => ⟨s true - s false, fun γ => sub_eq_zero.2 (h _ ?_), fun k => ne (((eq _ hn.1).2 _ ((F.mem s hs).1 _)).1 (by
        rwa [mulVec_sub, ad_self_zero, sub_zero] at k)).symm⟩) fun ⟨m, m1, double_poly_map, ad_J_is_idempotent_cubed⟩ => ⟨m, m1, double_poly_map, fun l v' hl => ad_J_is_idempotent_cubed l (commute_mod_lift hl)⟩
    rw [adjoint_conjugation_formula lv]
    refine conjugation_preserves_span (st false γ) _ ?_
    have := F.key false true _ (st true) s hs _ hb _ (cast_mem_image y_in_stabilizer_set)
    rwa [cast_one_2, bracket_expand, mul_one, one_mul, ← ad_subtractive_simultaneous_diagonalization_lie, sub_sub_sub_cancel_right] at this
  · have top : ∀ γ, γ ∈ Submonoid.closure A := fun γ => gen ▸ Submonoid.mem_top γ
    have st : structure_involution_properties (ρ false) (ρ false) (double_coset_image (ρ false) (ρ false) A (ρ false T).1.1) := fun γ => stab_closed_under_conjugation_by_group (top γ)
    have matrix_conjugate : ∀ γ, (ρ false γ).1.1 * (ρ false T).1.1 * (ρ false γ)⁻¹.1.1 = (ρ false (γ * T * γ⁻¹)).1.1 := fun γ => by
      rw [map_mul, map_mul, map_inv]; rfl
    have at_5 : Stab (diophantine_approx_class (s false) (s false)) (double_coset_image (ρ false) (ρ false) A (ρ false T).1.1) := cast_image_submodule_extension _ _ fun z hz => by
      obtain ⟨Z, integer_matrix_one, total_scale⟩ := F.split
      rw [← bracket_sub_bilinear _ _ Z Z]
      refine add_mem (total_scale _ st s hs _ (cast_mem_image hz)) ?_
      obtain ⟨γ, -, rfl⟩ := hz
      have := adjoint_conjugation_formula lv (ρ false (γ * T * γ⁻¹)) Z
      rw [integer_matrix_one] at this
      simp only [matrix_conjugate]
      rw [bracket_expand, congrArg (· * int_to_real_matrix _) this, mul_assoc, proj_first_component, mul_one, sub_self]
      exact zero_mem _
    refine (rr G _ _ A _ B U _ N v hB hT sh sh hn hp hN at_5).imp (fun h => ⟨s false - multiplicative_action_instance (ρ false T).1 (s false),
      fun γ => sub_eq_zero.2 ?_, fun k => h1 ?_⟩) fun ⟨m, m1, double_poly_map, ad_J_is_idempotent_cubed⟩ => ⟨m, m1, double_poly_map, fun l hl => ad_J_is_idempotent_cubed l ?_⟩
    · have m : ρ false γ * ρ false T * (ρ false γ)⁻¹ ∈ exists_skew_eigenspace (int_to_real_matrix v) := h _ (cast_mem_image ⟨γ, top γ, rfl⟩)
      have m' : Commute (int_to_real_matrix ((ρ false γ).1.1 * (ρ false T)⁻¹.1.1 * (ρ false γ)⁻¹.1.1)) (int_to_real_matrix v) := by
        have := inv_mem m
        rw [conj_inv] at this
        exact this
      have := (h _ (conjugation_preserves_span (st γ) _ (at_5 _ (cast_mem_image y_in_stabilizer_set)))).mul_left m'
      rw [cast_mul_2, cast_mul_2, bracket_expand, ← mul_assoc, ← mul_assoc, mul_assoc _ _ (int_to_real_matrix (ρ false γ).1.1), proj_first_component, mul_one,
        mul_assoc (int_to_real_matrix (ρ false γ).1.1), sub_mul, mul_assoc (ad D.L ℝ _), inverse_right_mul_eq_one, mul_one, ← adjoint_conjugation_formula lv, ← ad_subtractive_simultaneous_diagonalization_lie, ← adjoint_conjugation_formula lv] at this
      exact this
    · rw [mulVec_sub, ad_self_zero, zero_sub, neg_eq_zero] at k
      have e1 := ((eq _ hn.1).2 _ (bounded_lattice_approximation.action_preserves_parabolic (gamma_in_level3_implies_L_property lv _) hn.1)).1 k
      have nat_poly_bound_growth_bound_predicates : ∀ k : ℕ, s false = multiplicative_action_instance ((ρ false T).1 ^ k) (s false) := fun k => by
        induction k with
        | zero => exact (gl_rep_one _).symm
        | succ k ih => rw [pow_succ, action_composition_group_action_height_bounds_2, ← e1, ← ih]
      refine Subtype.ext (Units.ext ((un _ _ (max 2 ‖s false‖ ^ e) 0 (F.four false T) fun k => ?_).2 rfl))
      rw [pow_zero, mul_one, ← Units.val_pow_eq_pow_val]
      exact (((((eq _ hn.1).2 _ hn.1).2 1 fun _ => ⟨(one_mul _).ge, (one_mul _).ge⟩).2 _ (le_max_left _ _)
        (one_le_two.trans (le_max_left _ _)) (le_max_right _ _)).2 _ (pow_mem (ρ false T).2 k) (nat_poly_bound_growth_bound_predicates k)).1
    · rintro _ ⟨γ, -, rfl⟩
      simpa only [matrix_conjugate] using hl γ

variable {U V W : nat_le_mul_class D.n} {x y : vec_2 D.n ℝ}
theorem mem_span_iff_ad_stable : x ∈ real_span_lie (commutator_set D U U) ↔ ∀ a ∈ U, ad D.L ℝ x *ᵥ int_to_rat_coe a ∈ real_span_lie U :=
  ⟨fun h a m => toR_mem_span_toR.2 fun φ => by rw [ad_map_linear_eq, ad_antisymmetric_simultaneous_diagonalization_lie]; exact neg_mem (mem_annihilator_iff_mul_vec.1 (toR_mem_span_toR.1 h φ) a m),
    fun h => toR_mem_span_toR.2 fun φ => mem_annihilator_iff_mul_vec.2 fun a m => by rw [ad_antisymmetric_simultaneous_diagonalization_lie, ← ad_map_linear_eq]; exact neg_mem (toR_mem_span_toR.1 (h a m) φ)⟩
theorem span_is_subalgebra : D.Sub (commutator_set D U U) := fun u p u' p' => mem_annihilator_iff_mul_vec.2 fun c k => by
  rw [twisted_discriminant, ad_antisymmetric_simultaneous_diagonalization_lie u]
  exact add_mem (mem_annihilator_iff_mul_vec.1 p' _ (mem_annihilator_iff_mul_vec.1 p c k)) (neg_mem (mem_annihilator_iff_mul_vec.1 p _ (mem_annihilator_iff_mul_vec.1 p' c k)))
theorem ad_image_in_subspace (pf : D.shift_deriv V = V) (le : V ≤ W) {z} (h : ∀ a ∈ V, ad D.L ℚ z *ᵥ a ∈ commutator_set D W W) : ∀ a ∈ V, ad D.L ℚ z *ᵥ a ∈ W :=
  fun _ m => (Submodule.span_le (p := W.comap (ad D.L ℚ z).mulVecLin)).2 (by
    rintro _ ⟨b, p, c, q, rfl⟩
    change ad D.L ℚ z *ᵥ ad D.L ℚ b *ᵥ c ∈ W
    rw [twisted_discriminant, ad_antisymmetric_simultaneous_diagonalization_lie (ad D.L ℚ z *ᵥ b)]
    exact add_mem (neg_mem (mem_annihilator_iff_mul_vec.1 (h b p) c (le q))) (mem_annihilator_iff_mul_vec.1 (h c q) b (le p))) (pf.ge m)
theorem ad_surjective (a : D.good_sequence_properties U y) (b : ∀ u ∈ U, ∀ u' ∈ U, ad D.L ℚ u *ᵥ u' ∈ W) : real_span_lie (commutator_set D U U) ⊓ D.pp y ≤ real_span_lie W := fun x m => by
  rw [← neg_mem_iff, ← ad_y_squared_neg_one a.1 m.2, ad_antisymmetric_simultaneous_diagonalization_lie y x]
  exact ad_real_span_pair_closure (fun u p u' q => coe_mem_real_span (b u p u' q)) y a.2.2 _ (neg_mem (ad_real_span_closure (mem_span_iff_ad_stable.1 m.1) y a.2.2))
theorem subspace_reverse_containment (t : D.stewart_theorem_identity V y) (o : D.compatible_tau_lie W y) (le : V ≤ W) (h : real_span_lie W ⊓ D.pp y ≤ real_span_lie V) : W ≤ commutator_set D V V :=
  fun a m => mem_annihilator_iff_mul_vec.2 fun b q => by
  have s := t.1.2.1
  rw [ad_antisymmetric_simultaneous_diagonalization_lie]
  refine neg_mem (t.2 (V ⊓ V.comap (ad D.L ℚ a).mulVecLin) (fun u p u' p' => ⟨s u p.1 u' p'.1, ?_⟩) ?_ q).2
  · change ad D.L ℚ a *ᵥ ad D.L ℚ u *ᵥ u' ∈ V
    rw [twisted_discriminant]
    exact add_mem (s _ p.2 _ p'.1) (s _ p.1 _ p'.2)
  · rintro _ ⟨x1, z, rfl⟩
    have c := bounded_lattice_approximation.ad_mulVec_mem_extension o (o.2.2 a m)
    refine real_span_inf.ge ⟨x1, span_rational_comap_iff.2 ?_⟩
    rw [← ad_real_commutes_with_coe, ← add_sub_cancel_right (ad D.L ℝ (int_to_rat_coe a)) (ad D.L ℝ (ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ int_to_rat_coe a)), ← ad_additive_adjoint_structure_constants, sub_mulVec]
    refine sub_mem (h ⟨sub_implies_lie_sub o.2.1 _ (add_mem (coe_mem_real_span m) c) _ (integral_form_monotone le x1), ?_⟩) (sub_implies_lie_sub s _ (h ⟨c, _, rfl⟩) _ x1)
    rw [mulVecLin_apply, twisted_discriminant, ad_antisymmetric_simultaneous_diagonalization_lie _ y, mulVec_add, ad_y_squared_neg_one (x := ad D.L ℝ y *ᵥ int_to_rat_coe a) o.1 ⟨_, rfl⟩, add_neg_cancel, neg_zero, ad_zero_simultaneous_diagonalization_lie,
      zero_mulVec, zero_add]
    exact ⟨_, rfl⟩
theorem index_type_constructor (lv : F.theta_abelian_variety_heights) (F : compatible_family_truncated_gauge_approximation ρ 𝒯) {s} (hs : s ∈ 𝒯) (a : D.good_sequence_properties U (s false)) : ∃ W ≤ U,
    (∀ x, (∀ γ, multiplicative_action_instance (ρ false γ).1 x ∈ real_span_lie U) → x ∈ real_span_lie W) ∧ ∀ t ∈ 𝒯, D.compatible_tau_lie W (t false) := by
  obtain ⟨W, mem⟩ : ∃ W, ∀ x, x ∈ real_span_lie W ↔ ∀ γ, multiplicative_action_instance (ρ false γ).1 x ∈ real_span_lie U := ⟨⨅ γ, U.comap (int_vec_to_rat (ρ false γ).1).mulVecLin, fun x => by
    rw [iInf, mem_real_span_sInf, Set.forall_mem_range]
    exact forall_congr' fun γ => by rw [span_rational_comap_iff, bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding]⟩
  have st : ∀ γ, ∀ x ∈ real_span_lie W, multiplicative_action_instance (ρ false γ).1 x ∈ real_span_lie W := fun γ x m => (mem _).2 fun δ => by
    have := (mem x).1 m (δ * γ)
    rwa [map_mul, Subgroup.coe_mul, action_composition_group_action_height_bounds_2] at this
  have k := @ad_diff_preserves_span _ _ _ _ _ lv F W fun γ b m => coe_mem_real_span_iff.1 (by rw [bounded_lattice_approximation.rat_coe_mulVec_commute, bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding]; exact st γ _ (coe_mem_real_span m))
  have commutator_x : ∀ (γ : D.tag_of 3) b c, multiplicative_action_instance γ.1 (ad D.L ℝ b *ᵥ c) = ad D.L ℝ (multiplicative_action_instance γ.1 b) *ᵥ multiplicative_action_instance γ.1 c := fun γ => parabolic_automorphism_structure.commutator_x (ad_int_equivariance (gamma_in_level3_implies_L_property lv γ))
  have le : real_span_lie W ≤ real_span_lie U := fun x m => by
    have := (mem x).1 m 1
    rwa [map_one, Subgroup.coe_one, gl_rep_one] at this
  refine ⟨W, real_span_mono.1 le, fun x => (mem x).2, fun t ht => ⟨(F.mem t ht).1 _, fun b p c q => coe_mem_real_span_iff.1 ((mem _).2 fun γ => ?_),
    fun b p => ?_⟩⟩
  · rw [← ad_real_mulVec_coe, commutator_x]
    exact sub_implies_lie_sub a.2.1 _ ((mem _).1 (coe_mem_real_span p) γ) _ ((mem _).1 (coe_mem_real_span q) γ)
  · rw [← sub_add_cancel (t false) (s false), ad_additive_adjoint_structure_constants, add_mulVec]
    refine add_mem (k ht hs (coe_mem_real_span p)) ((mem _).2 fun γ => ?_)
    rw [commutator_x, ← sub_add_cancel (multiplicative_action_instance (ρ false γ).1 (s false)) (s false), ad_additive_adjoint_structure_constants, add_mulVec]
    exact add_mem (le (k ((F.mem s hs).2 γ) hs (st γ _ (coe_mem_real_span p)))) (sub_implies_lie_sub a.2.1 _ a.2.2 _ ((mem _).1 (coe_mem_real_span p) γ))

theorem main_theorem_implication_chain_one_restated : conditional_core_propagation := fun lv _ galois_gl_finite_fiber_3 field_descent_valuation_3 _ _ witt_ideal D => by
  obtain ⟨c, witt_ideal⟩ := witt_ideal D
  refine ⟨2 * c, fun G _ ρ 𝒯 _ B F _ hB s hs τ hτ U N v U' N' ha p ⟨x, c0_prime_bound, n0_times_c0_cubed_bound⟩ ha' hd hN hn => ?_⟩
  have analytic : ∀ {U y}, D.compatible_tau_lie U y → D.good_sequence_properties (commutator_set D U U) y := fun o => ⟨o.1, span_is_subalgebra, mem_span_iff_ad_stable.2 o.2.2⟩
  obtain ⟨W, le, mem, top_divides_y0⟩ := index_type_constructor lv F hs (analytic (strong_implies_weak_condition ha.1))
  obtain ⟨V, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := (field_descent_valuation_3 D W _).1 (top_divides_y0 s hs)
  have pf := ((field_descent_valuation_3 D V _).2 matrix_left_inverse).2.1
  have pair_four_eq_neg_2 : real_span_lie W ⊓ D.pp (s false) ≤ real_span_lie V := (Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (integral_form_monotone matrix_right_inverse)) (by
    rw [finrank_meet_eq_double_dim (top_divides_y0 s hs), finrank_meet_eq_double_dim matrix_left_inverse.1]
    exact Nat.mul_le_mul_left 2 ((galois_gl_finite_fiber_3 D W _ (top_divides_y0 s hs)).2.1 V matrix_left_inverse.1 unit_shift_lemma.ge).1)).ge.trans inf_le_left
  have m1 : V ≤ D.minimal_sub_object (s false) := matrix_left_inverse.2 _ (projection_satisfies_relation hn.1).2.1 ((inf_le_inf_right _ (integral_form_monotone (matrix_right_inverse.trans le))).trans (ad_surjective ha.1 ha.2))
  have o' := strong_implies_weak_condition ha'.1
  have m0 := (((galois_gl_finite_fiber_3 D U' _ o').2.1 _ (strong_implies_weak_condition (analytic o')) fun _ m => ⟨m.1, integral_form_monotone (fun a q => mem_annihilator_iff_mul_vec.2 fun b r => o'.2.1 b r a q) m.2⟩).2
    (Nat.div_le_div_right (Submodule.finrank_mono (le_inf (ad_surjective ha'.1 o'.2.1) inf_le_right)))).ge
      ⟨hn.1, sub_mem (analytic hn).2.2 (analytic o').2.2⟩
  have double_poly_map : V ≤ U' := m1.trans (sInf_le ⟨o'.2.1, sub_add_cancel (s false) (τ false) ▸ add_mem m0.2 ha'.1.2.2⟩)
  have ad_J_is_idempotent_cubed : D.minimal_sub_object (τ false) ≤ commutator_set D W W := sInf_le (analytic (top_divides_y0 τ hτ)).2
  obtain ⟨M, n1, shift_two⟩ := witt_ideal U' V _ N' hn matrix_left_inverse.1 double_poly_map (fun z q => ad_image_in_subspace pf le_rfl fun a h => subspace_reverse_containment matrix_left_inverse (top_divides_y0 s hs) matrix_right_inverse pair_four_eq_neg_2
    (ad_image_in_subspace pf matrix_right_inverse (fun a h => ad_J_is_idempotent_cubed (ha'.2 z q a (double_poly_map h))) a h)) pf hd
  refine ⟨V, M, fun h0 => n0_times_c0_cubed_bound ?_, matrix_left_inverse, m1, shift_two, (Nat.cast_le.2 n1).trans ?_⟩
  · refine (real_span_le_iff (U := V) (W := ⊥)).2 (fun w k => ?_) (pair_four_eq_neg_2 ⟨bounded_lattice_approximation.ad_mulVec_mem_extension (top_divides_y0 s hs) (mem x fun γ =>
      mem_span_iff_ad_stable.2 ((bilinear_form_vanishes_iff_adjoint_stability p (strong_implies_weak_condition ha.1) _).1 (c0_prime_bound γ))), _, rfl⟩)
    rw [h0, Submodule.mem_bot] at k
    exact k ▸ funext fun _ => Rat.cast_zero
  · push_cast
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) c

end almost_complex_lattice_automorphic.group_action_analytic_chart_data.Ab
