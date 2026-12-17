import Proofs.group_decomposition_bound
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition
open Matrix almost_complex_lattice_automorphic.L
open frobenius_lift_framework (graded_structure)
variable {n l : ℕ} {H : graded_structure n l} {R : Type} [CommRing R]
open differential_order (spanning_communicator_condition integer_vector_equiv graded_hopf_algebra_structure PerfectoidData)
open IsLocalRing
variable {Λ : lie_algebra_basis_structure l} {g g' θ θ' M : sq_matrix n R} {y z : vec_2 n R} {J : Ideal R}

open Classical in
variable (H R Λ) in
def domain_conditions (b : Fin n) : sq_matrix n R := diagonal fun a => if H.wt a - H.wt b ∈ Λ then 1 else 0
theorem centralizer_iff_commutes_with_diagonals : g ∈ approx_condition_A H R Λ ↔ ∀ b, g * domain_conditions H R Λ b = domain_conditions H R Λ b * g :=
  ⟨fun h b => Matrix.ext fun p q => by
    rw [domain_conditions, mul_diagonal, diagonal_mul, mul_comm]
    by_cases c : H.wt p - H.wt q ∈ Λ
    · have e : H.wt p - H.wt b ∈ Λ ↔ H.wt q - H.wt b ∈ Λ := by rw [← sub_add_sub_cancel _ (H.wt q)]; exact add_mem_cancel_left c
      exact (em (H.wt q - H.wt b ∈ Λ)).elim (fun d => by rw [if_pos d, if_pos (e.2 d)]) fun d => by rw [if_neg d, if_neg (mt e.1 d)]
    · rw [h p q c, mul_zero, mul_zero],
  fun h p q (c : _ ∉ Λ) => by
    have := congrFun₂ (h q) p q
    rwa [domain_conditions, mul_diagonal, diagonal_mul, if_neg c, if_pos (by simp), mul_one, zero_mul] at this⟩
theorem inverse_commutes_with_commutant {P : sq_matrix n R} (e : g * g' = 1) (h : g * P = P * g) : g' * P = P * g' := by
  rw [← mul_one (g' * P), ← e, mul_assoc, ← mul_assoc P, ← h, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
theorem inverse_preserves_centralizer (e : g * g' = 1) (h : g ∈ approx_condition_A H R Λ) : g' ∈ approx_condition_A H R Λ := centralizer_iff_commutes_with_diagonals.2 fun b => inverse_commutes_with_commutant e (centralizer_iff_commutes_with_diagonals.1 h b)
theorem unit_separated_ring.conjugate_preserves_centralizer (γ : unit_separated_ring H R) (hm : parabolic_automorphism_structure H.L θ) (e : θ * θ' = 1) (k : θ ∈ peirce_condition H R Λ) (hg : g ∈ G H Λ ⊤) : θ * g * θ' ∈ approx_condition_A H R Λ :=
  centralizer_iff_commutes_with_diagonals.2 fun b => by
    have e' := mul_eq_one_comm.1 e
    have q : ∀ y ∈ vanishing_submodule_algebraic_group_decomposition H R Λ, Commute (ad H.L R y) (θ' * domain_conditions H R Λ b * θ) := fun y a => by
      rw [Commute, SemiconjBy, mul_assoc _ θ, hm, mul_assoc θ' _ (_ * θ), ← mul_assoc (domain_conditions H R Λ b), ← centralizer_iff_commutes_with_diagonals.1 (ad_vanishing_in_weight_support (k y a)), hm.ad_linear_expansion e]
      simp only [← mul_assoc, e', one_mul]
    have := differential_order.induction_on_G (P := fun g => Commute g (θ' * domain_conditions H R Λ b * θ)) (fun u _ => Matrix.ext fun p r => by
      obtain ⟨h, d, hd, h0, -, d2⟩ := γ.at_4
      have := congrFun₂ (q h fun a c => h0 a fun f => c (f ▸ zero_mem Λ)).eq p r
      rw [hd, mul_diagonal, diagonal_mul, mul_comm _ (d r), ← sub_eq_zero, ← sub_mul] at this
      rw [differential_order.diagonal_torus_element_root_group_frobenius, mul_diagonal, diagonal_mul, mul_comm]
      exact (em (H.wt p = H.wt r)).elim (fun c => by rw [c]) fun c => by rw [(d2 p r c).mul_right_eq_zero.1 this, zero_mul, zero_mul])
      (fun i _ c a _ => ((Commute.one_left _).add_left ((q _ (single_in_vanishing c)).smul_left _)).add_left (((q _ (single_in_vanishing c)).pow_left 2).smul_left _))
      (fun _ _ => Commute.mul_left) hg
    rw [← mul_one (_ * domain_conditions H R Λ b), ← e, mul_assoc θ g, mul_assoc θ, mul_assoc g, mul_assoc θ, ← mul_assoc _ θ θ', mul_assoc g, this.eq]
    simp only [← mul_assoc, e, one_mul]
variable (H Λ J) in
def graded_submodule_with_ideal : Submodule R (vec_2 n R) := vanishing_submodule_algebraic_group_decomposition H R Λ ⊓ .pi Set.univ fun _ => J
theorem ad_maps_into_ideal (h : ∀ i, y i ∈ J) (a b) : ad H.L R y a b ∈ J := by
  rw [ad, Matrix.sum_apply]; exact sum_mem fun i _ => J.mul_mem_right _ (h i)
theorem ring_hom_preserves_graded_submodule (σ : R →+* R) (s : ∀ b ∈ J, σ b ∈ J) (k : θ ∈ peirce_condition H R Λ) (h : y ∈ graded_submodule_with_ideal H Λ J) : θ *ᵥ (σ ∘ y) ∈ graded_submodule_with_ideal H Λ J :=
  ⟨k _ (map_preserves_algebraic_group_decomposition_2 σ h.1), fun a _ => show ∑ b, θ a b * σ (y b) ∈ J from J.sum_mem fun b _ => J.mul_mem_left _ (s _ (h.2 b trivial))⟩
section
variable (left_kernel_of_one_minus_eps : ∀ a ∈ J, ∀ b ∈ J, a * b = 0)
include left_kernel_of_one_minus_eps
theorem twist_unit {N : sq_matrix n R} (h : ∀ a b, M a b ∈ J) (h' : ∀ a b, N a b ∈ J) : M * N = 0 :=
  Matrix.ext fun _ _ => Matrix.mul_apply.trans (Finset.sum_eq_zero fun _ _ => left_kernel_of_one_minus_eps _ (h _ _) _ (h' _ _))
theorem ad_exponential_additive (h : y ∈ graded_submodule_with_ideal H Λ J) (h' : z ∈ graded_submodule_with_ideal H Λ J) : (1 + ad H.L R y) * (1 + ad H.L R z) = 1 + ad H.L R (y + z) := by
  rw [mul_add, mul_one, add_mul, one_mul, twist_unit left_kernel_of_one_minus_eps (ad_maps_into_ideal fun i => h.2 i trivial) (ad_maps_into_ideal fun i => h'.2 i trivial), add_zero, ad_additive_adjoint_structure_constants, add_assoc]
theorem ad_mul_identity_equiv (h : ∀ a b, M a b ∈ J) (y) : (1 + M) * ad H.L R y = ad H.L R ((1 + M) *ᵥ y) * (1 + M) ↔
    ad H.L R (M *ᵥ y) = M * ad H.L R y - ad H.L R y * M := by
  rw [add_mulVec, one_mulVec, ad_additive_adjoint_structure_constants, add_mul, add_mul, mul_add, mul_add, one_mul, mul_one, mul_one,
    twist_unit left_kernel_of_one_minus_eps (ad_maps_into_ideal (y := M *ᵥ y) fun i => show ∑ b, M i b * y b ∈ J from J.sum_mem fun b _ => J.mul_mem_right _ (h i b)) h, add_zero, add_assoc, add_right_inj, eq_sub_iff_add_eq', eq_comm]
theorem unit_separated_ring.exists_unipotent_decomposition (γ : unit_separated_ring H R) (hg : g ∈ transcendence_flatness_framework H R Λ.toAddSubmonoid) (h : comparison_condition J g 1) : ∃ y ∈ graded_submodule_with_ideal H Λ J, g = 1 + ad H.L R y := by
  obtain ⟨y, e⟩ := γ.ad_surjective fun i => (ad_mul_identity_equiv left_kernel_of_one_minus_eps h _).1 (by rw [add_sub_cancel]; exact hg.1 _)
  refine ⟨y, ⟨fun _ => γ.support_function_set (e ▸ sub_mem hg.2 (diagonal_mem_unipotent_submonoid (zero_mem Λ) _)), fun i _ => Ideal.Quotient.eq_zero_iff_mem.1 (congrFun
    ((γ.map (Ideal.Quotient.mk J)).inj (y := Ideal.Quotient.mk J ∘ y) ?_) i)⟩, by rw [← e, add_sub_cancel]⟩
  rw [← map_ad_map, ← e]; exact Matrix.ext fun a b => Ideal.Quotient.eq_zero_iff_mem.2 (h a b)
theorem unit_separated_ring.unipotent_in_group (γ : unit_separated_ring H R) (δ : graded_hopf_algebra_structure H R) (h : y ∈ graded_submodule_with_ideal H Λ J) : 1 + ad H.L R y ∈ G H Λ ⊤ := by
  have := isLocalHom_of_le_jacobson_bot J fun a b => Ideal.mem_jacobson_bot.2 fun c =>
    IsUnit.of_mul_eq_one (1 - a * c) (by linear_combination (-c * c) * left_kernel_of_one_minus_eps a b a b)
  have e := ad_exponential_additive left_kernel_of_one_minus_eps h (neg_mem h)
  rw [add_neg_cancel, ad_zero_simultaneous_diagonalization_lie, add_zero] at e
  have s := add_mem (diagonal_mem_unipotent_submonoid (zero_mem Λ) _ : (1 : sq_matrix n R) ∈ approx_condition_A H R Λ) (ad_vanishing_in_weight_support h.1)
  refine γ.lift δ _ (Ideal.Quotient.mk_surjective (I := J)) (fun v => (ad_mul_identity_equiv left_kernel_of_one_minus_eps (ad_maps_into_ideal fun i => h.2 i trivial) v).2 (ad_antisymmetry_lie_algebra_adjoint_properties _ _)) e s (inverse_preserves_centralizer e s) ?_
  rw [map_add, map_one, show (Ideal.Quotient.mk J).mapMatrix _ = 0 from Matrix.ext fun a b =>
    Ideal.Quotient.eq_zero_iff_mem.2 (ad_maps_into_ideal (fun i => h.2 i trivial) a b), add_zero]
  exact one_mem _
end
theorem congruence_iff_mod_reduction : comparison_condition J g g' ↔ (Ideal.Quotient.mk J).mapMatrix g = (Ideal.Quotient.mk J).mapMatrix g' :=
  ⟨fun h => Matrix.ext fun a b => Ideal.Quotient.eq.2 (h a b), fun h a b => Ideal.Quotient.eq.1 (congrFun₂ h a b)⟩
variable (γ : unit_separated_ring H R) (δ : graded_hopf_algebra_structure H R) (I : Ideal R) [IsAdicComplete I R]
include γ δ
theorem unit_separated_ring.ultralimit {p : ℕ → sq_matrix n R → Prop} (st : ∀ j, ∀ h ∈ G H Λ ⊤, p j h → ∃ h' ∈ G H Λ ⊤, p (j + 1) h' ∧ comparison_condition (I ^ (j + 1)) h h')
    (hg : g ∈ G H Λ ⊤) (h0 : p 0 g) : ∃ h ∈ G H Λ ⊤, comparison_condition I g h ∧ ∀ j, ∃ h', p j h' ∧ comparison_condition (I ^ j) h' h := by
  choose! s s1 s2 cancellation_mod_three using st
  let f : ℕ → sq_matrix n R := fun j => j.rec g s
  have f1 : ∀ j, f j ∈ G H Λ ⊤ ∧ p j (f j) := fun j => j.rec ⟨hg, h0⟩ fun j a => ⟨s1 j _ a.1 a.2, s2 j _ a.1 a.2⟩
  have f2 := fun j => cancellation_mod_three j _ (f1 j).1 (f1 j).2
  choose h hh using fun a b => IsPrecomplete.prec' (I := I) (fun j => f j a b) ((AdicCompletion.isAdicCauchy_iff I R _).2 fun j =>
    SModEq.sub_mem.2 (by rw [smul_eq_mul, Ideal.mul_top]; exact Ideal.pow_le_pow_right j.le_succ (f2 j a b)))
  have l_fixes_vector_c : ∀ j, comparison_condition (I ^ j) (f j) (of h) := fun j a b => by simpa [SModEq.sub_mem] using hh a b j
  have bracket_mul_vec_commute_phi : ∀ j, (Ideal.Quotient.mk (I ^ j)).mapMatrix (of h) ∈ G H Λ ⊤ := fun j => congruence_iff_mod_reduction.1 (l_fixes_vector_c j) ▸ map_matrix_preserves_group _ γ.two (f1 j).1
  have z : ∀ a : R, (∀ j, Ideal.Quotient.mk (I ^ j) a = 0) → a = 0 := fun a e => IsHausdorff.haus' (I := I) a fun j =>
    SModEq.zero.2 (by rw [smul_eq_mul, Ideal.mul_top]; exact Ideal.Quotient.eq_zero_iff_mem.1 (e j))
  have := isLocalHom_of_le_jacobson_bot (I ^ 1) ((pow_one I).trans_le (IsAdicComplete.le_jacobson_bot I))
  obtain ⟨h', e⟩ := ((isUnit_iff_isUnit_det _).2 (isUnit_of_map_unit (Ideal.Quotient.mk (I ^ 1)) (of h).det (by
    rw [RingHom.map_det]; exact (isUnit_iff_isUnit_det _).1 ((γ.map (Ideal.Quotient.mk _)).G_is_in_domain (bracket_mul_vec_commute_phi 1)).1))).exists_right_inv
  have sh : of h ∈ approx_condition_A H R Λ := fun a b c => z _ fun j => ((γ.map (Ideal.Quotient.mk _)).group_G_le_weight_submonoid (bracket_mul_vec_commute_phi j)).2 a b c
  refine ⟨of h, γ.lift δ _ Ideal.Quotient.mk_surjective (of_commute_condition fun i => sub_eq_zero.1 (Matrix.ext fun a b => z _ fun j => congrFun₂
    ((ring_hom_commutes_commutator (Ideal.Quotient.mk (I ^ j)) _ i).trans (sub_eq_zero.2 (((γ.map (Ideal.Quotient.mk _)).group_G_le_weight_submonoid (bracket_mul_vec_commute_phi j)).1 _))) a b)) e sh (inverse_preserves_centralizer e sh) (bracket_mul_vec_commute_phi 1),
    pow_one I ▸ congruence_iff_mod_reduction.2 ((congruence_iff_mod_reduction.1 (f2 0)).trans (congruence_iff_mod_reduction.1 (l_fixes_vector_c 1))), fun j => ⟨_, (f1 j).2, l_fixes_vector_c j⟩⟩
theorem unit_separated_ring.conjugation_mod_ideal_lift (σ : R →+* R) (hσ : ∀ a ∈ I, σ a ∈ I) (hm : parabolic_automorphism_structure H.L θ) (e : θ * θ' = 1) (k : θ ∈ peirce_condition H R Λ) (hg : g * θ' ∈ G H Λ ⊤)
    (unique_solution_bound : ∀ (A : Type) [CommRing A] [Algebra R A] (J : Ideal A) (τ : A →+* A), Function.Surjective (algebraMap R A) →
      τ.comp (algebraMap R A) = (algebraMap R A).comp σ → (∀ a ∈ I, ∀ b ∈ J, a • b = 0) → (∀ a ∈ J, ∀ b ∈ J, a * b = 0) → (∀ b ∈ J, τ b ∈ J) →
      ∀ y ∈ graded_submodule_with_ideal H Λ J, ∀ h h' : sq_matrix n A, h * h' = 1 → h * (algebraMap R A).mapMatrix g * τ.mapMatrix h' = (1 + ad H.L A y) * (algebraMap R A).mapMatrix θ →
        ∃ z ∈ graded_submodule_with_ideal H Λ J, z + y = (algebraMap R A).mapMatrix θ *ᵥ (τ ∘ z))
    {h₀} (h0 : h₀ ∈ G H Λ ⊤) (h1 : comparison_condition I (h₀ * g) (θ * σ.mapMatrix h₀)) : ∃ h ∈ G H Λ ⊤, comparison_condition I h₀ h ∧ h * g = θ * σ.mapMatrix h := by
  have e' := mul_eq_one_comm.1 e
  have sp : ∀ j, I ^ j ≤ (I ^ j).comap σ := fun j => (Ideal.pow_right_mono (show I ≤ I.comap σ from hσ) j).trans (Ideal.le_comap_pow σ j)
  obtain ⟨h, a, b, c⟩ := γ.ultralimit δ I (p := fun j h => comparison_condition (I ^ (j + 1)) (h * g) (θ * σ.mapMatrix h)) (fun j h a b => by
    let π := Ideal.Quotient.mk (I ^ (j + 2))
    have sj : Function.Surjective π := Ideal.Quotient.mk_surjective
    let τ := Ideal.quotientMap _ σ (sp (j + 2))
    have t : τ.comp π = π.comp σ := Ideal.quotientMap_comp_mk _
    have m : ∀ a, π a ∈ (I ^ (j + 1)).map π ↔ a ∈ I ^ (j + 1) := fun a => Ideal.mem_quotient_iff_mem (Ideal.pow_le_pow_right (by omega))
    have z : ∀ a ∈ I, ∀ b ∈ (I ^ (j + 1)).map π, π a * b = 0 := fun a p => sj.forall.2 fun b q =>
      Ideal.Quotient.eq_zero_iff_mem.2 (pow_succ' I (j + 1) ▸ Ideal.mul_mem_mul p ((m b).1 q))
    have z' : ∀ a ∈ (I ^ (j + 1)).map π, ∀ b ∈ (I ^ (j + 1)).map π, a * b = 0 := sj.forall.2 fun a p => z a (Ideal.pow_le_self (by omega) ((m a).1 p))
    obtain ⟨h', a1, a2, a3⟩ := γ.G_has_inverses a
    have a_le_t_minus_invR_times_J_with_Q := map_matrix_preserves_group σ γ.two a1
    obtain ⟨y, one_le_y_x, y2⟩ := (γ.map π).exists_unipotent_decomposition z' (g := π.mapMatrix (h * (g * θ') * (θ * σ.mapMatrix h' * θ'))) (Λ := Λ)
      ⟨map_preserves_algebraic_group_decomposition_4 π ((γ.group_G_le_weight_submonoid (mul_mem a hg)).1.mul ((hm.mul (γ.group_G_le_weight_submonoid a_le_t_minus_invR_times_J_with_Q).1).mul (hm.action_preserves_membership e))),
        weight_scaled_matrix_map_ring_hom π (weight_support_mul (γ.group_G_le_weight_submonoid (mul_mem a hg)).2 (γ.conjugate_preserves_centralizer hm e k a_le_t_minus_invR_times_J_with_Q) (differential_order.cone_closed_under_addition_root_group_frobenius Λ))⟩ fun p q => by
      rw [← map_one π.mapMatrix, ← map_sub]
      refine (m _).2 (congruence_iff_mod_reduction.2 ?_ p q)
      rw [← mul_assoc h, mul_assoc, mul_assoc θ, ← mul_assoc θ', e', one_mul, map_mul, congruence_iff_mod_reduction.1 b, ← map_mul,
        differential_order.product_of_inverses e (by rw [← map_mul, a2, map_one])]
    replace y2 : π.mapMatrix h * π.mapMatrix g * τ.mapMatrix (π.mapMatrix h') = (1 + ad H.L _ y) * π.mapMatrix θ := by
      rw [← y2, factorial_power_bound_inductive_growth_and_conjugacy_bounds, t, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds, ← map_mul, ← map_mul, ← map_mul]
      simp only [mul_assoc, ← mul_assoc θ' θ, e', one_mul, mul_one]
    obtain ⟨v, v1, v2⟩ := unique_solution_bound _ _ τ sj t z z' (sj.forall.2 fun b q => (m _).2 (sp _ ((m b).1 q))) y one_le_y_x _ _ (by rw [← map_mul, a2, map_one]) y2
    have := isLocalHom_of_le_jacobson_bot (I ^ (j + 2)) ((Ideal.pow_le_self (by omega)).trans (IsAdicComplete.le_jacobson_bot I))
    obtain ⟨r, r1, r2⟩ := G_over_A_lifts_to_top π γ.two sj ((γ.map π).unipotent_in_group z' (δ.map π) v1)
    refine ⟨_, mul_mem r1 a, congruence_iff_mod_reduction.2 (show π.mapMatrix _ = π.mapMatrix _ from ?_), congruence_iff_mod_reduction.2 ?_⟩
    · rw [map_mul _ θ, factorial_power_bound_inductive_growth_and_conjugacy_bounds, ← t, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds, ← mul_one (π.mapMatrix (r * h * g)), ← map_one (τ.comp π).mapMatrix, ← a3, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds]
      simp only [map_mul, r2, ← mul_assoc]
      rw [mul_assoc (1 + _), mul_assoc (1 + _), y2, ← mul_assoc, ad_exponential_additive z' v1 one_le_y_x, v2, map_add, map_one, map_ad_map, mul_add, add_mul, map_preserves_algebraic_group_decomposition_4 π hm,
        one_mul, mul_one]
      rfl
    · rw [map_mul, congruence_iff_mod_reduction.1 (show comparison_condition _ r 1 from fun p q => (m _).1 ?_), map_one, one_mul]
      exact Set.mem_of_eq_of_mem (congrFun₂ (show π.mapMatrix (r - 1) = _ by rw [map_sub, r2, map_one, add_sub_cancel_left]) p q)
        (ad_maps_into_ideal (fun i => v1.2 i trivial) p q)) h0 ((pow_one I).symm ▸ h1)
  refine ⟨h, a, b, sub_eq_zero.1 (Matrix.ext fun p q => IsHausdorff.haus' (I := I) _ fun j => SModEq.zero.2 ?_)⟩
  obtain ⟨h', c1, c2⟩ := c j
  rw [smul_eq_mul, Ideal.mul_top]
  refine congruence_iff_mod_reduction.2 ?_ p q
  rw [map_mul, map_mul, ← congruence_iff_mod_reduction.1 c2, ← congruence_iff_mod_reduction.1 (show comparison_condition _ (σ.mapMatrix h') (σ.mapMatrix h) from fun p q => Set.mem_of_eq_of_mem (map_sub σ _ _).symm (Ideal.mem_comap.1 (sp j (c2 p q)))),
    ← map_mul, ← map_mul]
  exact congruence_iff_mod_reduction.1 fun p q => Ideal.pow_le_pow_right j.le_succ (c1 p q)
omit γ δ

def trace_JAJA (τ : R →+* R) (g : sq_matrix n R) : ℕ → sq_matrix n R
  | 0 => 1
  | m + 1 => g * τ.mapMatrix (trace_JAJA τ g m)
theorem normalized_eval_congruence (τ : R →+* R) (g : sq_matrix n R) (m) : trace_JAJA τ g m = ((List.range m).map fun j => g.map (τ ^ j : R →+* R)).prod := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [trace_JAJA, ih, map_list_prod, List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map, List.map_map]
    exact congrArg (fun f => g * ((List.range m).map f).prod) (funext fun j => by simp only [Function.comp, Nat.succ_eq_add_one, pow_succ']; rfl)
theorem iterated_twist_commutes_with_map {A : Type} [CommRing A] {φ : R →+* A} {σ τ} (e : RingHom.comp τ φ = φ.comp σ) (g : sq_matrix n R) (m) :
    φ.mapMatrix (trace_JAJA σ g m) = trace_JAJA τ (φ.mapMatrix g) m := by
  induction m with
  | zero => exact map_one _
  | succ m ih => rw [trace_JAJA, trace_JAJA, map_mul, factorial_power_bound_inductive_growth_and_conjugacy_bounds, ← e, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds, ih]
theorem iterated_twist_conjugation_formula (τ : R →+* R) (e : θ * θ' = 1) (m) : trace_JAJA τ (θ * g * τ.mapMatrix θ') m = θ * trace_JAJA τ g m * (τ ^ m).mapMatrix θ' := by
  induction m with
  | zero => exact (((congrArg₂ _ (mul_one θ) rfl)).trans e).symm
  | succ m ih =>
    rw [trace_JAJA, trace_JAJA, ih, mul_assoc _ (τ.mapMatrix θ'), ← map_mul, ← mul_assoc θ', ← mul_assoc θ', mul_eq_one_comm.1 e, one_mul, map_mul, pow_succ', ← mul_assoc,
      mul_assoc θ]
    rfl
theorem good_growth_via_composition (reg : ring_closure_property) : primitive_root_conjugation := fun n l H σ => by
  obtain ⟨c1, c0, h1⟩ := exists_uniform_bound_for_structural_properties reg σ
  obtain ⟨c2, -, h2⟩ := σ.parameterized_level_map
  refine ⟨c1 + c2, by omega, fun Λ O _ _ _ _ τ e ζ ok exists_derivative_operator pr integer_matrix_one t1 t2 g hg hn => ?_⟩
  obtain ⟨γ, δ⟩ := h2 _ le_add_self O ok.unit'
  obtain ⟨γ', δ', t_is_divisible_by_p⟩ := h1 _ le_self_add _ (map_natCast (residue O) _ ▸ ok.unit'.map (residue O))
  have sum_bounded_by_next_growth : (RingHom.id _).comp (residue O) = (residue O).comp τ := RingHom.ext fun a => (Ideal.Quotient.eq.2 (t2 a)).symm
  have e0 : (e : ResidueField O) ≠ 0 := (map_natCast (residue O) _ ▸ exists_derivative_operator.map (residue O)).ne_zero
  have : NeZero e := ⟨fun f => e0 (by simp [f])⟩
  rw [← normalized_eval_congruence] at hn
  obtain ⟨h, a1, _, a2, u, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := γ'.decomposition_with_commuting_factors δ' (t_is_divisible_by_p Λ) (map_matrix_preserves_group _ γ.two hg)
  obtain ⟨z, -, rfl⟩ := differential_order.mem_torus_iff_diagonal.1 a2
  obtain ⟨-, bound_iterated, k_leq_R_bound⟩ := γ'.triangular_decomposition_triviality (one_mem _) (pow_mem a2 e) (pow_mem a3 e) (by
    have q : ∀ m, trace_JAJA (RingHom.id _) ((residue O).mapMatrix g) m = (residue O).mapMatrix g ^ m := fun m =>
      m.rec rfl fun m ih => by rw [trace_JAJA, ih, pow_succ']; rfl
    rw [one_mul, ← Commute.mul_pow ackermann_bound_by_A, ← (γ'.G_is_in_domain a1).1.mul_left_inj, ← (SemiconjBy.pow_right a_le_t_minus_invR_times_J_with_Q e).eq, ← q, ← iterated_twist_commutes_with_map sum_bounded_by_next_growth, hn, map_one, mul_one, one_mul])
  obtain rfl : u = 1 := sub_eq_zero.1 (mem_all_levels_implies_zero (H := H) (S := Λ) (ν := 1) fun j => j.rec (γ'.up_positive_definite_criterion.1 a3).2 fun j ih => by
    have := mem_filter_decreasing (product_in_filtration_algebraic_group_decomposition (differential_order.cone_closed_under_addition_root_group_frobenius Λ) (sum_mem fun i (_ : i ∈ Finset.range e) => (γ'.up_positive_definite_criterion.1 (pow_mem a3 i)).2) ih) (show j + 1 ≤ _ by omega)
    rwa [Finset.sum_sub_distrib, sub_mul, geom_sum_mul, k_leq_R_bound, sub_self, zero_sub, neg_mem_iff, Finset.sum_const, Finset.card_range, smul_mul_assoc,
      one_mul, ← Nat.cast_smul_eq_nsmul (ResidueField O), Submodule.smul_mem_iff _ e0] at this)
  choose ν _ hν using fun j => pr.eq_pow_of_pow_eq_one (ξ := (z j).1) (by
    obtain ⟨b, f⟩ := σ.base.1 j
    simpa [differential_order.diagonal_torus_element_root_group_frobenius, diagonal_pow, f, differential_order.prod_pow_units_single] using congrFun₂ bound_iterated b b)
  replace a1 := G_over_A_lifts_to_top _ γ.two residue_surjective a1
  obtain ⟨h, a1, rfl⟩ := a1
  have total_scale : Units.map τ ζ = ζ := Units.ext (Units.mul_inv_eq_one.1 (sub_eq_zero.1 ((isUnit_of_map_unit (residue O) _ (by
      have : residue O (τ ζ * ζ⁻¹.1) = 1 := by rw [map_mul, ← RingHom.comp_apply _ τ, ← sum_bounded_by_next_growth, RingHom.id_comp, ← map_mul, ζ.mul_inv, map_one]
      simpa only [map_sum, map_pow, this, one_geom_sum] using e0.isUnit)).mul_right_eq_zero.1 ((geom_sum_mul (τ ζ * ζ⁻¹.1) e).trans (by
        rw [mul_pow, ← map_pow, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, inv_pow, integer_matrix_one]; simp)))))
  obtain ⟨d, d1, d2, d3, D4_vec_mul_injective⟩ : ∃ d, d = H.nat_poly_bound_growth_bound_predicates (fun j => ν j) ζ ∧ d ∈ G H Λ ⊤ ∧ τ.mapMatrix d = d ∧ d ^ e = 1 :=
    ⟨_, rfl, torus_in_group_G (differential_order.mem_T _ _), by rw [phi_map_matrix_commutes, total_scale], by rw [power_le_exp_ge_two, integer_matrix_one, one_in_span]⟩
  obtain ⟨d', complex_sum_bounded_by, derivation_six_is_zero, -⟩ := γ.G_has_inverses d2
  obtain ⟨k, matrix_right_inverse, -, matrix_left_inverse⟩ := γ.conjugation_mod_ideal_lift δ (maximalIdeal O) τ (fun a b => by simpa using add_mem (t2 a) b) (γ.group_G_le_weight_submonoid d2).1 derivation_six_is_zero
    (fun _ a => mulVec_composite_vanishing (γ.group_G_le_weight_submonoid d2).2 a (differential_order.cone_closed_under_addition_root_group_frobenius Λ)) (mul_mem hg complex_sum_bounded_by) (fun A _ _ J ρ sj r1 _ minimum_exponential_sum_implies_zero_derivative fin24_to_fin4_integer_table y one_le_y_x p p' p1 p2 => by
      have gamma_map := γ.map (algebraMap O A)
      have s2 := map_matrix_preserves_group (algebraMap O A) γ.two d2
      have cancellation_mod_three := congrArg (algebraMap O A).mapMatrix d3
      have existence_bound_nat_param := congrArg (algebraMap O A).mapMatrix D4_vec_mul_injective
      have iterated_ack_right_bound := iterated_twist_conjugation_formula (g := (algebraMap O A).mapMatrix g) ρ p1 e
      rw [p2, ← iterated_twist_commutes_with_map r1, hn, map_one, mul_one, show ρ ^ e = 1 from RingHom.ext (sj.forall.2 fun a => by
        rw [RingHom.coe_pow, ← Function.Semiconj.iterate_right (fun a => (RingHom.congr_fun r1 a).symm) e a, ← RingHom.coe_pow, t1]; rfl)] at iterated_ack_right_bound
      rw [factorial_power_bound_inductive_growth_and_conjugacy_bounds, ← r1, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds] at cancellation_mod_three
      rw [map_pow, map_one] at existence_bound_nat_param
      generalize (algebraMap O A).mapMatrix d = D at *
      let S : ℕ → vec_2 n A := fun m => m.rec 0 fun _ v => y + D *ᵥ (ρ ∘ v)
      have S1 : ∀ m, S m ∈ graded_submodule_with_ideal H Λ J ∧ trace_JAJA ρ ((1 + ad H.L A y) * D) m = (1 + ad H.L A (S m)) * D ^ m := fun m =>
        m.rec ⟨zero_mem _, by simp [trace_JAJA, S, ad_zero_simultaneous_diagonalization_lie]⟩ fun m ih =>
          have a := ring_hom_preserves_graded_submodule ρ fin24_to_fin4_integer_table (fun _ a => mulVec_composite_vanishing (gamma_map.group_G_le_weight_submonoid s2).2 a (differential_order.cone_closed_under_addition_root_group_frobenius Λ)) ih.1
          ⟨add_mem one_le_y_x a, by
            rw [trace_JAJA, ih.2, map_mul, map_pow, cancellation_mod_three, map_add, map_one, map_ad_map, mul_assoc, ← mul_assoc D, mul_add, (gamma_map.group_G_le_weight_submonoid s2).1, mul_one,
              ← one_add_mul, ← mul_assoc, ← mul_assoc, ad_exponential_additive minimum_exponential_sum_implies_zero_derivative one_le_y_x a, mul_assoc, pow_succ']⟩
      have extended_structure_polynomial_ring_hom_triangulation : S e = 0 := gamma_map.inj (add_eq_left.1 (((S1 e).2.trans (by rw [existence_bound_nat_param, mul_one])).symm.trans (iterated_ack_right_bound.trans p1)))
      obtain ⟨r, hr⟩ := (map_natCast (algebraMap O A) e ▸ exists_derivative_operator.map (algebraMap O A)).exists_left_inv
      have sl2_triple_structure_matrix_determinant_diophantine_approximation := (Finset.sum_range_succ S e).symm.trans (Finset.sum_range_succ' S e)
      rw [extended_structure_polynomial_ring_hom_triangulation, show S 0 = 0 from rfl, add_zero, add_zero] at sl2_triple_structure_matrix_determinant_diophantine_approximation
      refine ⟨-r • ∑ m ∈ Finset.range e, S m, Submodule.smul_mem _ _ (sum_mem fun m _ => (S1 m).1), ?_⟩
      rw [show ρ ∘ (-r • ∑ m ∈ Finset.range e, S m) = -r • ∑ m ∈ Finset.range e, ρ ∘ S m from funext fun i => by
        simp [left_inv_eq_right_inv (show ρ r * e = 1 by rw [← map_natCast ρ, ← map_mul, hr, map_one]) ((mul_comm _ _).trans hr)],
        mulVec_smul, mulVec_sum, sl2_triple_structure_matrix_determinant_diophantine_approximation]
      simp only [S, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_add, ← Nat.cast_smul_eq_nsmul A, smul_smul, neg_mul, hr]
      module) a1 (congruence_iff_mod_reduction.2 (show (residue O).mapMatrix _ = (residue O).mapMatrix _ by
        rw [map_mul, map_mul, a_le_t_minus_invR_times_J_with_Q, mul_one, factorial_power_bound_inductive_growth_and_conjugacy_bounds, ← sum_bounded_by_next_growth, d1, phi_map_matrix_commutes, differential_order.diagonal_of_coroot]
        exact congrArg (differential_order.diagonal_torus_element_root_group_frobenius H · * _) (funext fun j => Units.ext (by simp [← hν]))))
  exact ⟨k, matrix_right_inverse, _, d1 ▸ matrix_left_inverse⟩

end almost_complex_lattice_automorphic.algebraic_group_decomposition
