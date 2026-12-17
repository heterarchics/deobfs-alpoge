import Mathlib
import Proofs.weierstrass_elliptic_functions

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.iterated_derivations

open elliptic_torsion_conjecture.weierstrass_period_bounds elliptic_torsion_conjecture.weierstrass_period_bounds.Z Module

noncomputable section

theorem compl_proj_lands_in_coord_subspace {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (recurrence_seq J) V)
    (x : Fin 4 → ℂ) : proj h x ∈ recurrence_seq J :=
  (Submodule.projectionOnto (recurrence_seq J) V h x).2

theorem compl_proj_zero_iff_in_complement {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (recurrence_seq J) V)
    (x : Fin 4 → ℂ) : proj h x = 0 ↔ x ∈ V :=
  Submodule.projection_apply_eq_zero_iff h

theorem compl_proj_id_on_coord_subspace {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (recurrence_seq J) V)
    {x : Fin 4 → ℂ} (hx : x ∈ recurrence_seq J) : proj h x = x :=
  Submodule.projection_apply_of_mem_left h hx

theorem compl_residual_in_complement {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (recurrence_seq J) V)
    (x : Fin 4 → ℂ) : x - proj h x ∈ V := by
  rw [← compl_proj_zero_iff_in_complement h, map_sub, compl_proj_id_on_coord_subspace h (compl_proj_lands_in_coord_subspace h x), sub_self]

theorem compl_proj_uniqueness {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (recurrence_seq J) V)
    {x y : Fin 4 → ℂ} (hy : y ∈ recurrence_seq J) (hxy : x - y ∈ V) : proj h x = y := by
  have h1 : proj h x - y ∈ recurrence_seq J := (recurrence_seq J).sub_mem (compl_proj_lands_in_coord_subspace h x) hy
  have h2 : proj h x - y ∈ V := by
    have := V.sub_mem hxy (compl_residual_in_complement h x)
    rwa [show x - y - (x - proj h x) = proj h x - y by abel] at this
  have h3 : proj h x - y = 0 := by
    have hd := h.disjoint
    rw [Submodule.disjoint_def] at hd
    exact hd _ h1 h2
  exact sub_eq_zero.mp h3

theorem coordinate_subspace_dimension (J : Finset (Fin 4)) : finrank ℂ (recurrence_seq J) = J.card := by
  classical
  let f : recurrence_seq J →ₗ[ℂ] (J → ℂ) :=
    { toFun := fun v i => (v : Fin 4 → ℂ) i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Bijective f := by
    constructor
    · intro v w hvw
      apply Subtype.ext
      funext i
      by_cases hi : i ∈ J
      · exact congrFun hvw ⟨i, hi⟩
      · rw [v.2 i hi, w.2 i hi]
    · intro g
      refine ⟨⟨fun i => if hi : i ∈ J then g ⟨i, hi⟩ else 0, fun i hi => by simp [hi]⟩, ?_⟩
      funext i
      simp [f]
  rw [(LinearEquiv.ofBijective f hf).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe]

theorem coord_subspace_empty_is_bot : recurrence_seq (∅ : Finset (Fin 4)) = ⊥ := by
  ext v
  simp only [Submodule.mem_bot]
  constructor
  · intro boolean_component_weight
    funext i
    exact boolean_component_weight i (Finset.notMem_empty i)
  · rintro rfl i _
    rfl

theorem integer_module_complement_existence (V : Submodule ℂ (Fin 4 → ℂ)) :
    ∃ J : Finset (Fin 4), IsCompl (recurrence_seq J) V := by
  classical
  let S := (Finset.univ : Finset (Finset (Fin 4))).filter fun J => Disjoint (recurrence_seq J) V
  have hS : S.Nonempty := ⟨∅, by simp [S, coord_subspace_empty_is_bot]⟩
  obtain ⟨J, h_smooth_perturbation, h_max_image_2⟩ := Finset.exists_max_image S Finset.card hS
  have left_kernel_of_one_minus_eps : Disjoint (recurrence_seq J) V := (Finset.mem_filter.mp h_smooth_perturbation).2
  refine ⟨J, left_kernel_of_one_minus_eps, ?_⟩
  rw [codisjoint_iff]
  by_contra kernel_nonzero
  have : ∃ i : Fin 4, Pi.single i (1 : ℂ) ∉ recurrence_seq J ⊔ V := by
    by_contra cubic_diophantine_bound_for_helper_fn
    simp only [not_exists, not_not] at cubic_diophantine_bound_for_helper_fn
    apply kernel_nonzero
    rw [eq_top_iff]
    intro x _
    rw [pi_eq_sum_univ x]
    refine Submodule.sum_mem _ fun i _ => ?_
    have := Submodule.smul_mem _ (x i) (cubic_diophantine_bound_for_helper_fn i)
    convert this using 1
    funext k
    by_cases hk : i = k
    · subst hk; simp
    · simp [Ne.symm hk, hk]
  obtain ⟨i, hi⟩ := this
  have h_not_mem : i ∉ J := by
    intro h_not_mem
    apply hi
    refine Submodule.mem_sup_left fun k hk => ?_
    have : k ≠ i := fun e => hk (e ▸ h_not_mem)
    simp [this]
  have hdis : Disjoint (recurrence_seq (insert i J)) V := by
    rw [Submodule.disjoint_def]
    intro x hx hxV
    have hy : x - x i • Pi.single i (1 : ℂ) ∈ recurrence_seq J := by
      intro k hk
      by_cases hki : k = i
      · subst hki; simp
      · have : k ∉ insert i J := by simp [hki, hk]
        simp [hx k this, hki]
    by_cases hxi : x i = 0
    · have : x ∈ recurrence_seq J := by
        have := hy
        rwa [hxi, zero_smul, sub_zero] at this
      exact (Submodule.disjoint_def.mp left_kernel_of_one_minus_eps) x this hxV
    · exfalso
      apply hi
      have : Pi.single i (1 : ℂ) = (x i)⁻¹ • (-(x - x i • Pi.single i (1 : ℂ)) + x) := by
        rw [neg_sub, sub_add_cancel, smul_smul, inv_mul_cancel₀ hxi, one_smul]
      rw [this]
      refine Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ (Submodule.mem_sup_right hxV))
      exact Submodule.mem_sup_left ((recurrence_seq J).neg_mem hy)
  have hmem : insert i J ∈ S := by simp [S, hdis]
  have := h_max_image_2 _ hmem
  rw [Finset.card_insert_of_notMem h_not_mem] at this
  omega

theorem to_lin_injective {l : ℂ} (Λ : lattice_relation_data l) : Function.Injective (Matrix.toLin' Λ.admissibility_condition_hensel_lift_isometry_admissibility) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  have h2 := congrFun hu 2
  have h3 := congrFun hu 3
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, lattice_relation_data.admissibility_condition_hensel_lift_isometry_admissibility, Fin.sum_univ_two] at h2 h3
  funext k
  fin_cases k
  · exact h2
  · exact h3

theorem finrank_eq_two_x {l : ℂ} (Λ : lattice_relation_data l) : finrank ℂ Λ.period_range_submodule = 2 := by
  unfold lattice_relation_data.period_range_submodule
  rw [LinearMap.finrank_range_of_inj (to_lin_injective Λ)]
  simp

theorem sig_zero_if_contained {l : ℂ} (Λ : lattice_relation_data l) {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)}
    (h : IsCompl (recurrence_seq J) V) (hWV : Λ.period_range_submodule ≤ V) : sig Λ h = 0 := by
  unfold sig
  have : Λ.period_range_submodule.map (proj h) = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨w, hw, rfl⟩
    exact (compl_proj_zero_iff_in_complement h w).mpr (hWV hw)
  rw [this, finrank_bot]

theorem sig_pos {l : ℂ} (Λ : lattice_relation_data l) {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)}
    (h : IsCompl (recurrence_seq J) V) (hWV : ¬ Λ.period_range_submodule ≤ V) : 1 ≤ sig Λ h := by
  unfold sig
  rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
  intro hb
  apply hWV
  intro w hw
  rw [← compl_proj_zero_iff_in_complement h]
  have : proj h w ∈ Λ.period_range_submodule.map (proj h) := ⟨w, hw, rfl⟩
  rw [hb] at this
  exact this

theorem sig_eq_two_if_disjoint {l : ℂ} (Λ : lattice_relation_data l) {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)}
    (h : IsCompl (recurrence_seq J) V) (hWV : Λ.period_range_submodule ⊓ V = ⊥) : sig Λ h = 2 := by
  unfold sig
  have hr : Λ.period_range_submodule.map (proj h) = LinearMap.range (proj h ∘ₗ Λ.period_range_submodule.subtype) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hi : Function.Injective (proj h ∘ₗ Λ.period_range_submodule.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have h1 : (w : Fin 4 → ℂ) ∈ V := (compl_proj_zero_iff_in_complement h w).mp hw
    have h2 : (w : Fin 4 → ℂ) ∈ Λ.period_range_submodule ⊓ V := ⟨w.2, h1⟩
    rw [hWV, Submodule.mem_bot] at h2
    exact Subtype.ext h2
  rw [hr, LinearMap.finrank_range_of_inj hi, finrank_eq_two_x]

theorem finsupp_of_fin_function {l : ℂ} (Λ : lattice_relation_data l) {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)}
    (h : IsCompl (recurrence_seq J) V) (c R : ℕ) (h_geom_decay_ne_zero : 1 ≤ c)
    (H : ∀ Γ : Finset (Fin 4 → ℂ), (∀ γ ∈ Γ, ∃ la ∈ Λ.transfer_structure_linear_algebra_transfer, proj h la = γ) →
      (∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ - γ' ∈ lattice_meet_coordinate Λ J → γ = γ') → Γ.card * c ≤ R) :
    ∃ m : ℕ, 1 ≤ m ∧ m * c ≤ R ∧ ∀ la ∈ Λ.transfer_structure_linear_algebra_transfer, (m : ℂ) • proj h la ∈ lattice_meet_coordinate Λ J := by
  classical
  let P : AddSubgroup (Fin 4 → ℂ) := Λ.transfer_structure_linear_algebra_transfer.map (proj h).toAddMonoidHom
  let Q : AddSubgroup P := (lattice_meet_coordinate Λ J).addSubgroupOf P
  have hcard : ∀ s : Finset (P ⧸ Q), s.card * c ≤ R := by
    intro s
    let rep : P ⧸ Q → Fin 4 → ℂ := fun g => ((Quotient.out g : P) : Fin 4 → ℂ)
    have hinj : Function.Injective rep := by
      intro g g' hgg
      rw [← Quotient.out_eq g, ← Quotient.out_eq g']
      change (QuotientAddGroup.mk (Quotient.out g) : P ⧸ Q) = QuotientAddGroup.mk (Quotient.out g')
      rw [QuotientAddGroup.eq]
      have : ((Quotient.out g : P) : Fin 4 → ℂ) = ((Quotient.out g' : P) : Fin 4 → ℂ) := hgg
      have : -(Quotient.out g : P) + Quotient.out g' = 0 := by
        apply Subtype.ext
        simp [this]
      rw [this]
      exact Q.zero_mem
    have := H (s.image rep) ?_ ?_
    · rwa [Finset.card_image_of_injective _ hinj] at this
    · intro γ hγ
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hγ
      obtain ⟨la, hla, he⟩ := (Quotient.out g : P).2
      exact ⟨la, hla, he⟩
    · intro γ hγ γ' hγ' hd
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hγ
      obtain ⟨g', _, rfl⟩ := Finset.mem_image.mp hγ'
      congr 1
      rw [← Quotient.out_eq g, ← Quotient.out_eq g']
      change (QuotientAddGroup.mk (Quotient.out g) : P ⧸ Q) = QuotientAddGroup.mk (Quotient.out g')
      rw [QuotientAddGroup.eq]
      show ((-(Quotient.out g : P) + Quotient.out g' : P) : Fin 4 → ℂ) ∈ lattice_meet_coordinate Λ J
      have : ((-(Quotient.out g : P) + Quotient.out g' : P) : Fin 4 → ℂ) = -(rep g - rep g') := by
        simp [rep]; abel
      rw [this]
      exact (lattice_meet_coordinate Λ J).neg_mem hd
  have h0 : (0 : Fin 4 → ℂ) ∈ lattice_meet_coordinate Λ J := (lattice_meet_coordinate Λ J).zero_mem
  have hc1 : c ≤ R := by
    have := H {0} (fun γ hγ => ⟨0, Λ.transfer_structure_linear_algebra_transfer.zero_mem, by rw [Finset.mem_singleton.mp hγ, map_zero]⟩)
      (fun γ hγ γ' hγ' _ => by rw [Finset.mem_singleton.mp hγ, Finset.mem_singleton.mp hγ'])
    simpa using this
  have hc : c ≠ 0 := by omega
  have hfin : Finite (P ⧸ Q) := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq (P ⧸ Q) (R + 1)
    have := hcard s
    rw [hs] at this
    have : (R + 1) * 1 ≤ (R + 1) * c := Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr hc)
    omega
  have h_frobenius := Fintype.ofFinite (P ⧸ Q)
  refine ⟨Nat.card (P ⧸ Q), Nat.card_pos, ?_, fun la hla => ?_⟩
  · have := hcard Finset.univ
    rwa [Finset.card_univ, ← Nat.card_eq_fintype_card] at this
  · have hx : proj h la ∈ P := ⟨la, hla, rfl⟩
    have hz : (Nat.card (P ⧸ Q) • (QuotientAddGroup.mk ⟨proj h la, hx⟩ : P ⧸ Q)) = 0 :=
      card_nsmul_eq_zero'
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hz
    have : ((Nat.card (P ⧸ Q) • (⟨proj h la, hx⟩ : P) : P) : Fin 4 → ℂ) ∈ lattice_meet_coordinate Λ J := hz
    rw [AddSubgroup.coe_nsmul] at this
    rwa [Nat.cast_smul_eq_nsmul]

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.iterated_derivations
