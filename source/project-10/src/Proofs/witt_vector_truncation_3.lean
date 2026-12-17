module
public import Proofs.lagrange_interpolation_setup

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.Loc
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.height_bound_implications.Core

variable {p : ℕ} [Fact p.Prime]

section section_name_22
variable {S : Type} [CommRing S]

theorem equiv_truncate_iff {n : ℕ} {a b : WittVector p S} :
    witt_vector_truncation_agreement_core_diophantine_approximation n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  constructor
  · intro h
    exact TruncatedWittVector.ext fun k => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
      exact h k k.isLt
  · intro h k hk
    have := congrArg (TruncatedWittVector.coeff ⟨k, hk⟩) h
    simpa only [WittVector.coeff_truncate] using this

omit [Fact p.Prime] [CommRing S] in
theorem witt_vector_truncate_symm {n : ℕ} {a b : WittVector p S} (h : witt_vector_truncation_agreement_core_diophantine_approximation n a b) : witt_vector_truncation_agreement_core_diophantine_approximation n b a :=
  fun k hk => (h k hk).symm

omit [Fact p.Prime] [CommRing S] in
theorem witt_vector_truncate_trans {n : ℕ} {a b c : WittVector p S} (h₁ : witt_vector_truncation_agreement_core_diophantine_approximation n a b) (h₂ : witt_vector_truncation_agreement_core_diophantine_approximation n b c) : witt_vector_truncation_agreement_core_diophantine_approximation n a c :=
  fun k hk => (h₁ k hk).trans (h₂ k hk)

theorem congruent_mod_mul_local_embedding_approximation {n : ℕ} {a a' c c' : WittVector p S} (ha : witt_vector_truncation_agreement_core_diophantine_approximation n a a') (hc : witt_vector_truncation_agreement_core_diophantine_approximation n c c') :
    witt_vector_truncation_agreement_core_diophantine_approximation n (a * c) (a' * c') := by
  rw [equiv_truncate_iff] at ha hc ⊢
  rw [map_mul, map_mul, ha, hc]

theorem congruent_mod_map {S' : Type} [CommRing S'] (f : S →+* S') {n : ℕ} {a b : WittVector p S} (h : witt_vector_truncation_agreement_core_diophantine_approximation n a b) :
    witt_vector_truncation_agreement_core_diophantine_approximation n (WittVector.map f a) (WittVector.map f b) := fun k hk => by
  rw [WittVector.map_coeff, WittVector.map_coeff, h k hk]

theorem truncate_commutes_aeval {ι : Type} (n : ℕ) (x : ι → WittVector p S) (P : MvPolynomial ι ℤ) :
    WittVector.truncate n (aeval x P) = aeval (fun l => WittVector.truncate n (x l)) P :=
  MvPolynomial.comp_aeval_apply x (WittVector.truncate n).toIntAlgHom P

theorem congruent_mod_aeval_local_embedding_approximation {ι : Type} {n : ℕ} {x x' : ι → WittVector p S} (h : ∀ l, witt_vector_truncation_agreement_core_diophantine_approximation n (x l) (x' l))
    (P : MvPolynomial ι ℤ) : witt_vector_truncation_agreement_core_diophantine_approximation n (aeval x P) (aeval x' P) := by
  have hf : (fun l => WittVector.truncate n (x l)) = fun l => WittVector.truncate n (x' l) :=
    funext fun l => equiv_truncate_iff.mp (h l)
  rw [equiv_truncate_iff, truncate_commutes_aeval, truncate_commutes_aeval, hf]

theorem truncate_unit_of_unit_coeff0 [CharP S p] (n : ℕ) {a : WittVector p S} (ha : IsUnit (a.coeff 0)) :
    IsUnit (WittVector.truncate n a) := by
  obtain ⟨u, hu⟩ := ha
  let t : WittVector p S := WittVector.teichmuller p (↑u⁻¹ : S)
  let m : WittVector p S := 1 - a * t
  have hm0 : m.coeff 0 = 0 := by
    show WittVector.constantCoeff m = 0
    have ha0 : WittVector.constantCoeff a = ↑u := hu.symm
    have height_of_finite_family_nonneg : WittVector.constantCoeff t = ↑u⁻¹ := WittVector.teichmuller_coeff_zero p _
    simp only [m, map_sub, map_one, map_mul, ha0, height_of_finite_family_nonneg, Units.mul_inv, sub_self]
  have hm : ∀ k, valuation_weight_filtration.witt_verschiebung_teichmuller.Z k (m ^ k) := by
    intro k
    induction k with
    | zero => exact fun l hl => absurd hl (Nat.not_lt_zero l)
    | succ k ih =>
      rw [pow_succ]
      refine valuation_weight_filtration.witt_verschiebung_teichmuller.Z.mul ih fun l hl => ?_
      obtain rfl : l = 0 := by omega
      exact hm0
  have hnil : IsNilpotent (WittVector.truncate n m) := ⟨n, by
    rw [← map_pow]
    exact TruncatedWittVector.ext fun l => by
      rw [WittVector.coeff_truncate, hm n l l.isLt, TruncatedWittVector.coeff_zero]⟩
  have h1 := hnil.isUnit_one_sub
  have h2 : 1 - WittVector.truncate n m = WittVector.truncate n a * WittVector.truncate n t := by
    rw [← map_one (WittVector.truncate n), ← map_sub, ← map_mul]
    simp [m]
  rw [h2] at h1
  exact isUnit_of_mul_isUnit_left h1

theorem cancel_mul_congruent_mod [CharP S p] {n : ℕ} {a c c' : WittVector p S} (ha : IsUnit (a.coeff 0))
    (h : witt_vector_truncation_agreement_core_diophantine_approximation n (a * c) (a * c')) : witt_vector_truncation_agreement_core_diophantine_approximation n c c' := by
  rw [equiv_truncate_iff, map_mul, map_mul] at h
  exact equiv_truncate_iff.mpr ((truncate_unit_of_unit_coeff0 n ha).mul_left_cancel h)

end section_name_22

section Evaluation
variable {K : Type} [CommRing K] {ι : Type}

omit [Fact p.Prime] in
theorem ev_congruent_mod_eq {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S] {z z' : tree_truncation_data p ι S}
    (h : ∀ l, witt_vector_truncation_agreement_core_diophantine_approximation (dep l) (z l) (z' l)) (Q : computable_with_exp_bound K dep) : ev K dep z Q = ev K dep z' Q := by
  have hf : (fun v : tree_node_tree_pullback_submodule dep => (z v.1.1).coeff v.1.2) = fun v => (z' v.1.1).coeff v.1.2 :=
    funext fun v => h v.1.1 v.1.2 v.2
  simp only [ev, hf]

theorem ev_map_algHom_local_embedding_approximation {dep : ι → ℕ} {S S' : Type} [CommRing S] [CommRing S'] [Algebra K S] [Algebra K S']
    (f : S →ₐ[K] S') (z : tree_truncation_data p ι S) (Q : computable_with_exp_bound K dep) : ev K dep (tree_truncation_data.map f.toRingHom z) Q = f (ev K dep z Q) := by
  simp only [ev, tree_truncation_data.map, MvPolynomial.comp_aeval_apply, WittVector.map_coeff]
  rfl

theorem ghost_map_eval_component {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S] (x : tree_truncation_data p ι S) (l : ι) :
    witt_vector_truncation_agreement_core_diophantine_approximation (dep l) (tree_truncation_data.map (ev K dep x).toRingHom (teichm_ller_lift p dep K) l) (x l) := by
  intro k hk
  show (WittVector.map _ (teichm_ller_lift p dep K l)).coeff k = _
  rw [WittVector.map_coeff]
  have hu : (teichm_ller_lift p dep K l).coeff k = X (⟨(l, k), hk⟩ : tree_node_tree_pullback_submodule dep) := by
    show (if h : k < dep l then X (⟨(l, k), h⟩ : tree_node_tree_pullback_submodule dep) else 0) = _
    simp only [hk, ↓reduceDIte]
  rw [hu]
  exact MvPolynomial.aeval_X _ _

theorem aeval_map_commute_local_embedding_approximation {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (z : tree_truncation_data p ι S)
    (P : MvPolynomial ι ℤ) : aeval (tree_truncation_data.map f z) P = WittVector.map f (aeval z P) :=
  (MvPolynomial.comp_aeval_apply z (WittVector.map f).toIntAlgHom P).symm

theorem coeff_aeval_via_ghost_eval {n : ℕ} {S : Type} [CommRing S] [Algebra K S] (x : tree_truncation_data p ι S) (P : MvPolynomial ι ℤ)
    {k : ℕ} (hk : k < n) :
    (aeval x P).coeff k = ev K (fun _ => n) x ((aeval (teichm_ller_lift p (fun _ : ι => n) K) P).coeff k) := by
  have h := congruent_mod_aeval_local_embedding_approximation (fun l => ghost_map_eval_component (K := K) (dep := fun _ : ι => n) x l) P
  rw [← h k hk, aeval_map_commute_local_embedding_approximation, WittVector.map_coeff]
  rfl

end Evaluation

end bounded_height_framework.height_bound_implications.Loc

open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.height_bound_implications.Core entropy_decomposition_determinant.probabilistic_independence_bounds in
theorem bounded_height_framework.height_bound_implications.Loc.local_global_witt_condition_instance : bounded_height_framework.height_bound_implications.Loc.global_witt_condition := by
  intro p _ σ ν ζ n D b i Q₀ R Ω _ _ j y hn hj p_j_eq_two_false
  set U := teichm_ller_lift p (fun _ : σ ⊕ ν => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) with hU
  set d : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : σ ⊕ ν => n) := (aeval U D).coeff 0 with d_finrank
  have hx0 : ∀ (S : Type) [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : tree_truncation_data p (σ ⊕ ν) S),
      (aeval x D).coeff 0 = ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : σ ⊕ ν => n) x d :=
    fun S _ _ x => coeff_aeval_via_ghost_eval x D hn
  have h_j_def : j d = (aeval (tree_truncation_data.map j.toRingHom U) D).coeff 0 := by
    rw [aeval_map_commute_local_embedding_approximation, WittVector.map_coeff]
    rfl
  by_cases moller_character_formula : (aeval (tree_truncation_data.map j.toRingHom U) D).coeff 0 = 0
  · have hd : d = 0 := hj (by rw [h_j_def, moller_character_formula, map_zero])
    intro S _ _ x y' hunit _
    rw [hx0, hd, map_zero] at hunit
    have : Subsingleton S := subsingleton_of_zero_eq_one (isUnit_zero_iff.mp hunit)
    exact Subsingleton.elim _ _
  obtain ⟨hB, hC⟩ := p_j_eq_two_false.resolve_left moller_character_formula
  have hd : d ≠ 0 := fun h => moller_character_formula (by rw [← h_j_def, h, map_zero])
  have h_jd_is_unit : IsUnit (j d) := IsUnit.mk0 _ (by rw [h_j_def]; exact moller_character_formula)
  have house_pow_le_pow_house : ∀ s : Submonoid.powers d, IsUnit (j s) := by
    rintro ⟨s, hs⟩
    obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hs
    simpa only [map_pow] using h_jd_is_unit.pow k
  let j' : Localization.Away d →ₐ[algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] Ω := IsLocalization.liftAlgHom (M := Submonoid.powers d) house_pow_le_pow_house
  let mem_A_of : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : σ ⊕ ν => n) →ₐ[algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] Localization.Away d := IsScalarTower.toAlgHom (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ _
  have h_j_prime_eq_j : ∀ a, j' (mem_A_of a) = j a := fun a => by
    simp [j', mem_A_of, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  have h_injective_4 : Function.Injective (algebraMap (computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : σ ⊕ ν => n)) (Localization.Away d)) :=
    IsLocalization.injective (M := Submonoid.powers d) (S := Localization.Away d)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
  have injective_j_prime : Function.Injective j' :=
    (IsLocalization.lift_injective_iff (M := Submonoid.powers d) (S := Localization.Away d)
      (g := j.toRingHom) house_pow_le_pow_house).mpr fun a c => ⟨fun h => by rw [h_injective_4 h], fun h => by rw [hj h]⟩
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω).injective p
  have : Nontrivial (Localization.Away d) := h_injective_4.nontrivial
  have : CharP (Localization.Away d) p :=
    charP_of_injective_algebraMap (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Localization.Away d)).injective p
  set target_type_from_choose_construction : tree_truncation_data p (σ ⊕ ν) (Localization.Away d) := tree_truncation_data.map mem_A_of.toRingHom U with h_intro_47
  have hDL : IsUnit ((aeval target_type_from_choose_construction D).coeff 0) := by
    rw [h_intro_47, aeval_map_commute_local_embedding_approximation, WittVector.map_coeff]
    simpa [mem_A_of] using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away d) d
  have hY : ∀ w, ∃ base_atom_hilbert_nullstellensatz_core : WittVector p (Localization.Away d), witt_vector_truncation_agreement_core_diophantine_approximation n (aeval target_type_from_choose_construction D * base_atom_hilbert_nullstellensatz_core) (aeval target_type_from_choose_construction (b w)) := by
    intro w
    obtain ⟨base_atom_hilbert_nullstellensatz_core, h_chain_a_bound⟩ := WittVector.truncate_surjective (p := p) (n := n) (R := Localization.Away d)
      ((truncate_unit_of_unit_coeff0 n hDL).unit⁻¹ * WittVector.truncate n (aeval target_type_from_choose_construction (b w)))
    refine ⟨base_atom_hilbert_nullstellensatz_core, equiv_truncate_iff.mpr ?_⟩
    rw [map_mul, h_chain_a_bound, ← mul_assoc, IsUnit.mul_val_inv, one_mul]
  choose Y hY using hY
  have h_ideal_map : tree_truncation_data.map j'.toRingHom target_type_from_choose_construction = tree_truncation_data.map j.toRingHom U := by
    funext l
    refine WittVector.ext fun k => ?_
    simp only [h_intro_47, tree_truncation_data.map, WittVector.map_coeff]
    exact h_j_prime_eq_j _
  have h_dual_deriv_2 : IsUnit ((aeval (tree_truncation_data.map j.toRingHom U) D).coeff 0) := IsUnit.mk0 _ moller_character_formula
  have h_monic_kernel_gen : ∀ w, witt_vector_truncation_agreement_core_diophantine_approximation n (WittVector.map j'.toRingHom (Y w)) (y w) := by
    intro w
    refine cancel_mul_congruent_mod h_dual_deriv_2 ?_
    have h1 := congruent_mod_map j'.toRingHom (hY w)
    rw [map_mul, ← aeval_map_commute_local_embedding_approximation, ← aeval_map_commute_local_embedding_approximation, h_ideal_map] at h1
    rw [hB w]
    exact h1
  have E : mem_A_of (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : σ => n) (fun l => U (.inl l)) Q₀)
      = mem_A_of ((U (.inr i)).coeff 0) ^ p ^ (n - 1) * ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ζ => n) Y R := by
    apply injective_j_prime
    have e1 : ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : σ => n) (fun l => tree_truncation_data.map j.toRingHom U (.inl l)) Q₀
        = j (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : σ => n) (fun l => U (.inl l)) Q₀) :=
      ev_map_algHom_local_embedding_approximation j (fun l => U (.inl l)) Q₀
    have eval_rename_sum_inr_eq_aeval_map : ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ζ => n) y R = j' (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ζ => n) Y R) := by
      rw [← ev_map_algHom_local_embedding_approximation]
      exact ev_congruent_mod_eq (fun w => witt_vector_truncate_symm (h_monic_kernel_gen w)) R
    rw [map_mul, map_pow, h_j_prime_eq_j, h_j_prime_eq_j, ← e1, ← eval_rename_sum_inr_eq_aeval_map]
    simpa only [tree_truncation_data.map, WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hC
  intro S _ _ x y' hunit heq
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact Subsingleton.elim _ _
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S).injective p
  set φ := ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : σ ⊕ ν => n) x with hφ
  have h_phi_3 : IsUnit (φ d) := by
    rw [← hx0 S x]
    exact hunit
  have phi_is_unit : ∀ s : Submonoid.powers d, IsUnit (φ s) := by
    rintro ⟨s, hs⟩
    obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hs
    simpa only [map_pow] using h_phi_3.pow k
  let φ' : Localization.Away d →ₐ[algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] S := IsLocalization.liftAlgHom (M := Submonoid.powers d) phi_is_unit
  have h_phi_extends : ∀ a, φ' (mem_A_of a) = φ a := fun a => by
    simp [φ', mem_A_of, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  have hUx : ∀ l, witt_vector_truncation_agreement_core_diophantine_approximation n (tree_truncation_data.map φ.toRingHom U l) (x l) := fun l =>
    ghost_map_eval_component (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dep := fun _ : σ ⊕ ν => n) x l
  have dot_product_unit : ∀ l, witt_vector_truncation_agreement_core_diophantine_approximation n (tree_truncation_data.map φ'.toRingHom target_type_from_choose_construction l) (x l) := by
    intro l
    have e : tree_truncation_data.map φ'.toRingHom target_type_from_choose_construction l = tree_truncation_data.map φ.toRingHom U l := by
      refine WittVector.ext fun k => ?_
      simp only [h_intro_47, tree_truncation_data.map, WittVector.map_coeff]
      exact h_phi_extends _
    rw [e]
    exact hUx l
  have norm_imag_bound : ∀ w, witt_vector_truncation_agreement_core_diophantine_approximation n (WittVector.map φ'.toRingHom (Y w)) (y' w) := by
    intro w
    refine cancel_mul_congruent_mod hunit (witt_vector_truncate_trans ?_ (witt_vector_truncate_symm (heq w)))
    have h1 := congruent_mod_map φ'.toRingHom (hY w)
    rw [map_mul, ← aeval_map_commute_local_embedding_approximation, ← aeval_map_commute_local_embedding_approximation] at h1
    exact witt_vector_truncate_trans (congruent_mod_mul_local_embedding_approximation (witt_vector_truncate_symm (congruent_mod_aeval_local_embedding_approximation dot_product_unit D)) fun _ _ => rfl)
      (witt_vector_truncate_trans h1 (congruent_mod_aeval_local_embedding_approximation dot_product_unit (b w)))
  have e1 : ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : σ => n) (fun l => x (.inl l)) Q₀
      = φ' (mem_A_of (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : σ => n) (fun l => U (.inl l)) Q₀)) := by
    rw [h_phi_extends, ← ev_map_algHom_local_embedding_approximation]
    exact ev_congruent_mod_eq (fun l => witt_vector_truncate_symm (hUx (.inl l))) Q₀
  have e2 : (x (.inr i)).coeff 0 = φ' (mem_A_of ((U (.inr i)).coeff 0)) := by
    rw [h_phi_extends, ← (hUx (.inr i)) 0 hn]
    simp [tree_truncation_data.map, WittVector.map_coeff]
  have eval_rename_sum_inr_eq_aeval_map : ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ζ => n) y' R = φ' (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ζ => n) Y R) := by
    rw [← ev_map_algHom_local_embedding_approximation]
    exact ev_congruent_mod_eq (fun w => witt_vector_truncate_symm (norm_imag_bound w)) R
  rw [e1, e2, eval_rename_sum_inr_eq_aeval_map, E, map_mul, map_pow]
