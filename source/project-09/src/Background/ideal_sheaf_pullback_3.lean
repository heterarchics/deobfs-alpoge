import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.ideal_sheaf_lifting
import Background.cosimplicial_transitions
import Background.ideal_sheaf_comap_support_2
import Background.ideal_sheaf_comap_support
import Background.saturation_ideal_localization
import Background.stalk_ideal_germ
import Background.ideal_sheaf_comap_stalk
import Background.closed_immersion_pullback
import Background.borel_dimension_induction
import Background.diagram_sequence_construction
import Background.diagram_morphism_tower
import Background.blowup_ideal_cochain
import Background.monomial_ideal_ordering
import Background.ideal_sheaf_list_equiv
import Background.divisor_cover_construction
import Background.filtration_iso_over_equiv
import Background.scheme_tower_projection
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

private theorem ideal_sheaf_comap_eq_of_eq {F : ℕ → Scheme.{u}} (K : ∀ i : ℕ, (F i).IdealSheafData)
    {a b : ℕ} (h : a = b) : (K b).comap (eqToHom (congrArg F h)) = K a := by
  subst h
  exact AlgebraicGeometry.Scheme.IdealSheafData.comap_id _

private theorem smooth_pullback_base_change {A B C D : Scheme.{u}} {f : A ⟶ B} {g : A ⟶ C}
    {h : B ⟶ D} {k : C ⟶ D} (sq : IsPullback f g h k) [AlgebraicGeometry.Smooth k] :
    AlgebraicGeometry.Smooth f :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Smooth) sq.flip inferInstance

private theorem flat_of_is_pullback_right {A B C D : Scheme.{u}} {f : A ⟶ B} {g : A ⟶ C}
    {h : B ⟶ D} {k : C ⟶ D} (sq : IsPullback f g h k) [AlgebraicGeometry.Flat k] :
    AlgebraicGeometry.Flat f :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Flat) sq.flip inferInstance

private theorem is_pullback_of_iso_left {P A C B : Scheme.{u}} (e : P ⟶ A) [IsIso e]
    (ψ : A ⟶ C) (h : C ⟶ B) (φ : A ⟶ B) (hψ : ψ ≫ h = φ)
    (huniq : ∀ (T : Scheme.{u}) (v : T ⟶ A) (u : T ⟶ C), u ≫ h = v ≫ φ → u = v ≫ ψ) :
    IsPullback (e ≫ ψ) e h φ := by
  have w : (e ≫ ψ) ≫ h = e ≫ φ := by rw [Category.assoc, hψ]
  refine IsPullback.of_isLimit' ⟨w⟩
    (Limits.PullbackCone.IsLimit.mk w (fun s => s.snd ≫ inv e) ?_ ?_ ?_)
  · intro s
    have h1 := huniq s.pt s.snd s.fst s.condition
    simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    exact h1.symm
  · intro s
    simp
  · intro s m _ exponential_inverse_for_level_two
    rw [← exponential_inverse_for_level_two]
    simp

private theorem exists_unique_lift_to_cover {A B : Scheme.{u}} (φ : A ⟶ B) (c : blowup_sequence B)
    (hinv : ∀ i : ℕ, i < c.length → ∀ ψ : A ⟶ c.blowup_sequence_term i,
      ψ ≫ c.stratum_inclusion i = φ → (c.center i).comap ψ = ⊤) :
    ∀ i : ℕ, i ≤ c.length → ∃ ψ : A ⟶ c.blowup_sequence_term i, ψ ≫ c.stratum_inclusion i = φ ∧
      ∀ (T : Scheme.{u}) (v : T ⟶ A) (u : T ⟶ c.blowup_sequence_term i), u ≫ c.stratum_inclusion i = v ≫ φ →
        u = v ≫ ψ := by
  intro i
  induction i with
  | zero =>
    intro _
    have : IsIso (c.stratum_inclusion 0) := by
      rw [blowup_sequence.tower_iso_zero_at_zero]
      infer_instance
    refine ⟨φ ≫ CategoryTheory.inv (c.stratum_inclusion 0), by simp, ?_⟩
    intro T v u h
    rw [← Category.assoc, ← h]
    simp
  | succ m ih =>
    intro hm
    obtain ⟨ψ, hψ, hu⟩ := ih (Nat.le_of_lt hm)
    have h_m_lt_card : m < c.length := hm
    have htop : (c.center m).comap ψ = ⊤ := hinv m h_m_lt_card ψ hψ
    have hbl : normalized_blowup (c.blowup_sequence_step m) (c.center m) := c.cosimplicial_object_succ_center_commutative m h_m_lt_card
    have h_locally_principal_4 : locally_principal_ideal ((c.center m).comap ψ) := by
      rw [htop]
      exact top_ideal_sheaf_satisfies_property _
    have h2 : c.blowup_sequence_step m ≫ c.stratum_inclusion m = c.stratum_inclusion (m + 1) := by
      rw [blowup_sequence.cosimplicial_object_succ_transition]
      exact c.stratum_inclusion_compat _
    refine ⟨hbl.lift ψ h_locally_principal_4, ?_, ?_⟩
    · have h1 : hbl.lift ψ h_locally_principal_4 ≫ c.blowup_sequence_step m = ψ := hbl.lift_factors_through_pi ψ h_locally_principal_4
      rw [← h2, ← Category.assoc, h1, hψ]
    · intro T v u h
      have h_equiv : u ≫ c.blowup_sequence_step m = v ≫ ψ := by
        refine hu T v (u ≫ c.blowup_sequence_step m) ?_
        rw [Category.assoc, h2]
        exact h
      have h_locally_principal : locally_principal_ideal ((c.center m).comap (v ≫ ψ)) := by
        rw [Scheme.IdealSheafData.comap_comp, htop]
        exact top_comap_satisfies_property v
      refine hbl.lifting_uniqueness_ideal_sheaf_smooth_resolution h_locally_principal h_equiv ?_
      rw [Category.assoc, hbl.lift_factors_through_pi ψ h_locally_principal_4]

private theorem ideal_sheaf_comap_step {X X' : Scheme.{u}} {φ : X' ⟶ X} {t' : blowup_sequence X'}
    {t : blowup_sequence X} (c : covering_data_ideal_sheaf_smooth_resolution φ t' t)
    (K : ∀ i : ℕ, (t.blowup_sequence_term i).IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.IsNoetherian (t.blowup_sequence_term i))
    (hrec : ∀ i : ℕ, i < t.length → K (i + 1) = ideal_sheaf_data_ker_of_morphism (t.blowup_sequence_step i) (t.center i) (K i))
    (j : ℕ) (hj : j ≤ t'.length) (i : ℕ) (hi : i < c.idx j)
    (h_ultrafilter_empty : ∀ j' : ℕ, j' < t'.length → c.idx j' ≠ i)
    (L : (t'.blowup_sequence_term j).IdealSheafData)
    (h : L = (K i).comap (c.cochain_morphism_arrow j hj i (le_of_lt hi))) :
    L = (K (i + 1)).comap (c.cochain_morphism_arrow j hj (i + 1) hi) := by
  have hilt : i < t.length := lt_of_lt_of_le hi (c.cochain_idx_bounded_by_length j hj)
  have : AlgebraicGeometry.IsNoetherian (t.blowup_sequence_term (i + 1)) := hN (i + 1) hilt
  have cover_by_balls : ((t.center i).comap (t.blowup_sequence_step i)).comap (c.cochain_morphism_arrow j hj (i + 1) hi) = ⊤ := by
    rw [← Scheme.IdealSheafData.comap_comp, ← c.cochain_arrow_succ_factorization j hj i hi]
    exact c.cochain_center_comap_top j hj i hi h_ultrafilter_empty
  rw [h, hrec i hilt,
    ideal_sheaf_smooth_resolution.ideal_sheaf_data_comap_eq_when_support_trivial (t.blowup_sequence_step i) (t.center i) (K i)
      (c.cochain_morphism_arrow j hj (i + 1) hi) cover_by_balls,
    ← Scheme.IdealSheafData.comap_comp, ← c.cochain_arrow_succ_factorization j hj i hi]

private theorem ideal_sheaf_comap_induction {X X' : Scheme.{u}} {φ : X' ⟶ X} {t' : blowup_sequence X'}
    {t : blowup_sequence X} (c : covering_data_ideal_sheaf_smooth_resolution φ t' t)
    (K : ∀ i : ℕ, (t.blowup_sequence_term i).IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.IsNoetherian (t.blowup_sequence_term i))
    (hrec : ∀ i : ℕ, i < t.length → K (i + 1) = ideal_sheaf_data_ker_of_morphism (t.blowup_sequence_step i) (t.center i) (K i))
    (j : ℕ) (hj : j ≤ t'.length) (L : (t'.blowup_sequence_term j).IdealSheafData) (i₀ : ℕ) (hi₀ : i₀ ≤ c.idx j)
    (h_ultrafilter_empty : ∀ i : ℕ, i₀ ≤ i → i < c.idx j → ∀ j' : ℕ, j' < t'.length → c.idx j' ≠ i)
    (h : L = (K i₀).comap (c.cochain_morphism_arrow j hj i₀ hi₀)) :
    ∀ i : ℕ, i₀ ≤ i → ∀ hi : i ≤ c.idx j, L = (K i).comap (c.cochain_morphism_arrow j hj i hi) := by
  intro i hii
  induction i, hii using Nat.le_induction with
  | base => intro _; exact h
  | succ p hp ih =>
    intro hi
    have p_lt_idx : p < c.idx j := hi
    exact ideal_sheaf_comap_step c K hN hrec j hj p p_lt_idx (h_ultrafilter_empty p hp p_lt_idx) L (ih (le_of_lt p_lt_idx))

private theorem flat_ideal_sheaf_rec_step {X X' : Scheme.{u}} {φ : X' ⟶ X} {t' : blowup_sequence X'}
    {t : blowup_sequence X} (c : covering_data_ideal_sheaf_smooth_resolution φ t' t) [AlgebraicGeometry.Flat φ]
    (K : ∀ i : ℕ, (t.blowup_sequence_term i).IdealSheafData) (K' : ∀ j : ℕ, (t'.blowup_sequence_term j).IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.IsNoetherian (t.blowup_sequence_term i))
    (hN' : ∀ j : ℕ, j ≤ t'.length → AlgebraicGeometry.IsNoetherian (t'.blowup_sequence_term j))
    (hrec : ∀ i : ℕ, i < t.length → K (i + 1) = ideal_sheaf_data_ker_of_morphism (t.blowup_sequence_step i) (t.center i) (K i))
    (h_sc_t_pow_succ : ∀ j : ℕ, j < t'.length →
      K' (j + 1) = ideal_sheaf_data_ker_of_morphism (t'.blowup_sequence_step j) (t'.center j) (K' j))
    (j : ℕ) (hj : j < t'.length)
    (h : K' j = (K (c.idx j)).comap (c.map j (le_of_lt hj))) :
    K' (j + 1) = (K (c.idx (j + 1))).comap (c.map (j + 1) hj) := by
  have idx_lt_length : c.idx j < t.length := c.idx_lt j hj
  have : AlgebraicGeometry.IsNoetherian (t.blowup_sequence_term (c.idx j + 1)) := hN (c.idx j + 1) idx_lt_length
  have : AlgebraicGeometry.IsNoetherian (t'.blowup_sequence_term (j + 1)) := hN' (j + 1) hj
  have : AlgebraicGeometry.Flat (c.map j (le_of_lt hj)) := c.flat_map_compat j (le_of_lt hj)
  have hsq := c.cochain_pullback_square j hj
  have key := ideal_sheaf_smooth_resolution.blowup_comap_flat_pullback_noetherian
    (t.blowup_sequence_step (c.idx j)) (c.map j (le_of_lt hj)) (t'.blowup_sequence_step j)
    (c.cochain_morphism_arrow (j + 1) hj (c.idx j + 1) (c.idx_strictly_increasing j hj)) hsq
    (t.center (c.idx j)) (K (c.idx j)) (t.cosimplicial_object_succ_center_commutative (c.idx j) idx_lt_length)
  have e1 : K (c.idx j + 1)
      = ideal_sheaf_data_ker_of_morphism (t.blowup_sequence_step (c.idx j)) (t.center (c.idx j)) (K (c.idx j)) :=
    hrec (c.idx j) idx_lt_length
  have e2 : K' (j + 1)
      = (K (c.idx j + 1)).comap (c.cochain_morphism_arrow (j + 1) hj (c.idx j + 1) (c.idx_strictly_increasing j hj)) := by
    rw [h_sc_t_pow_succ j hj, e1, key, h, c.h_comap_eq_center j hj]
  have h_ultrafilter_empty : ∀ i : ℕ, c.idx j + 1 ≤ i → i < c.idx (j + 1) →
      ∀ j' : ℕ, j' < t'.length → c.idx j' ≠ i :=
    fun i h1 h2 => c.cochain_idx_unique_between j hj i h1 h2
  have hfin := ideal_sheaf_comap_induction c K hN hrec (j + 1) hj (K' (j + 1)) (c.idx j + 1)
    (c.idx_strictly_increasing j hj) h_ultrafilter_empty e2 (c.idx (j + 1)) (c.idx_strictly_increasing j hj) le_rfl
  rw [c.cochain_arrow_at_idx_eq_map (j + 1) hj] at hfin
  exact hfin

private theorem flat_ideal_sheaf_full_pullback {X X' : Scheme.{u}} {φ : X' ⟶ X} {t' : blowup_sequence X'}
    {t : blowup_sequence X} (c : covering_data_ideal_sheaf_smooth_resolution φ t' t) [AlgebraicGeometry.Flat φ]
    (K : ∀ i : ℕ, (t.blowup_sequence_term i).IdealSheafData) (K' : ∀ j : ℕ, (t'.blowup_sequence_term j).IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.IsNoetherian (t.blowup_sequence_term i))
    (hN' : ∀ j : ℕ, j ≤ t'.length → AlgebraicGeometry.IsNoetherian (t'.blowup_sequence_term j))
    (house_zero_eq_zero_house_function_and_theta_polynomials : K' 0 = (K 0).comap (c.cochain_morphism_arrow 0 (Nat.zero_le _) 0 (Nat.zero_le _)))
    (hrec : ∀ i : ℕ, i < t.length → K (i + 1) = ideal_sheaf_data_ker_of_morphism (t.blowup_sequence_step i) (t.center i) (K i))
    (h_sc_t_pow_succ : ∀ j : ℕ, j < t'.length →
      K' (j + 1) = ideal_sheaf_data_ker_of_morphism (t'.blowup_sequence_step j) (t'.center j) (K' j)) :
    K' t'.length = (K t.length).comap c.top_stratum_inclusion := by
  have main : ∀ (j : ℕ) (hj : j ≤ t'.length), K' j = (K (c.idx j)).comap (c.map j hj) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h_ultrafilter_empty : ∀ i : ℕ, 0 ≤ i → i < c.idx 0 → ∀ j' : ℕ, j' < t'.length → c.idx j' ≠ i :=
        fun i _ h2 => c.cochain_idx_below_zero_unique i h2
      have hfin := ideal_sheaf_comap_induction c K hN hrec 0 hj (K' 0) 0 (Nat.zero_le _) h_ultrafilter_empty house_zero_eq_zero_house_function_and_theta_polynomials
        (c.idx 0) (Nat.zero_le _) le_rfl
      rw [c.cochain_arrow_at_idx_eq_map 0 hj] at hfin
      exact hfin
    | succ m ih =>
      intro hj
      exact flat_ideal_sheaf_rec_step c K K' hN hN' hrec h_sc_t_pow_succ m hj (ih (Nat.le_of_lt hj))
  have multi_index_state_construction := main t'.length le_rfl
  have h_top_stratum_eq : c.top_stratum_inclusion = c.map t'.length le_rfl ≫ eqToHom (congrArg t.blowup_sequence_term c.idx_length_eq) := rfl
  rw [multi_index_state_construction, h_top_stratum_eq, Scheme.IdealSheafData.comap_comp, ideal_sheaf_comap_eq_of_eq]
  exact c.idx_length_eq

namespace covering_data_ideal_sheaf_smooth_resolution

section section_scope_4

variable {X X' : Scheme.{u}} {φ : X' ⟶ X}

theorem smooth_map_of_smooth_morphism {s' : blowup_sequence X'} {s : blowup_sequence X} (c : covering_data_ideal_sheaf_smooth_resolution φ s' s)
    [AlgebraicGeometry.Smooth φ] (j : ℕ) (hj : j ≤ s'.length) :
    AlgebraicGeometry.Smooth (c.map j hj) :=
  smooth_pullback_base_change (c.isPullback j hj)

theorem smooth_terminal_map {s' : blowup_sequence X'} {s : blowup_sequence X} (c : covering_data_ideal_sheaf_smooth_resolution φ s' s)
    [AlgebraicGeometry.Smooth φ] : AlgebraicGeometry.Smooth c.top_stratum_inclusion :=
  smooth_pullback_base_change c.covering_data_terminal_pullback

theorem flat_terminal_map {s' : blowup_sequence X'} {s : blowup_sequence X} (c : covering_data_ideal_sheaf_smooth_resolution φ s' s)
    [AlgebraicGeometry.Flat φ] : AlgebraicGeometry.Flat c.top_stratum_inclusion :=
  flat_of_is_pullback_right c.covering_data_terminal_pullback

end section_scope_4

section resolution_approximation_system

variable {k k' : Type u} [Field k] [Field k']
variable {X Y : Scheme.{u}}
variable {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k')}
variable {g : Y ⟶ X}
variable {I : X.IdealSheafData} {I' : Y.IdealSheafData} {m : ℕ}
variable {E : List X.IdealSheafData} {E' : List Y.IdealSheafData}

abbrev ideal_sheaf_pullback_condition {S : tower_with_ideal_data p I m E} {S' : tower_with_ideal_data q I' m E'}
    (c : covering_data_ideal_sheaf_smooth_resolution g S'.toblowup_sequence S.toblowup_sequence)
    (K : ∀ i : ℕ, (S.blowup_sequence_term i).IdealSheafData) (K' : ∀ j : ℕ, (S'.blowup_sequence_term j).IdealSheafData)
    (j : ℕ) (hj : j ≤ S'.length) (i : ℕ) (hi : i ≤ c.idx j) : Prop :=
  K' j = (K i).comap (c.cochain_morphism_arrow j hj i hi)

theorem flat_ideal_sheaf_terminal_pullback {s : deformation_data_ideal_sheaf_smooth_resolution p I m E} {s' : deformation_data_ideal_sheaf_smooth_resolution q I' m E'}
    (d : covering_data_ideal_sheaf_smooth_resolution g s'.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence)
    [AlgebraicGeometry.Flat g]
    (K : ∀ i : ℕ, (s.obj i).IdealSheafData) (K' : ∀ j : ℕ, (s'.obj j).IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i))
    (hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j))
    (house_zero_eq_zero_house_function_and_theta_polynomials : K' 0 = (K 0).comap (d.cochain_morphism_arrow 0 (Nat.zero_le _) 0 (Nat.zero_le _)))
    (hrec : ∀ i : ℕ, i < s.length →
      K (i + 1) = ideal_sheaf_data_ker_of_morphism (s.map i) (s.center i) (K i))
    (h_sc_t_pow_succ : ∀ j : ℕ, j < s'.length →
      K' (j + 1) = ideal_sheaf_data_ker_of_morphism (s'.map j) (s'.center j) (K' j)) :
    K' s'.length = (K s.length).comap d.top_stratum_inclusion := by
  refine flat_ideal_sheaf_full_pullback d K K' ?_ ?_ house_zero_eq_zero_house_function_and_theta_polynomials ?_ ?_
  · intro i hi
    exact hN i hi
  · intro j hj
    exact hN' j hj
  · intro i hi
    rw [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_map_eq, deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_center_eq]
    exact hrec i hi
  · intro j hj
    rw [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_map_eq, deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_center_eq]
    exact h_sc_t_pow_succ j hj

end resolution_approximation_system

end covering_data_ideal_sheaf_smooth_resolution

theorem trivial_source_cover_lift {A B : Scheme.{u}} (φ : A ⟶ B)
    (n : blowup_sequence A) (c : blowup_sequence B) (hn : n.length = 0)
    (hinv : ∀ i : ℕ, i < c.length → ∀ ψ : A ⟶ c.blowup_sequence_term i,
      ψ ≫ c.stratum_inclusion i = φ → (c.center i).comap ψ = ⊤) :
    stratification_lift φ n c := by
  obtain ⟨ψ, hψ, huniq⟩ := exists_unique_lift_to_cover φ c hinv c.length le_rfl
  have hlt : ∀ j : ℕ, ¬ j < n.length := by
    intro j hj
    rw [hn] at hj
    exact Nat.not_lt_zero j hj
  refine covering_data_ideal_sheaf_smooth_resolution.covering_data_implies_relation
    { idx := fun _ => c.length
      map := fun j _ => n.stratum_inclusion j ≫ ψ
      idx_length_eq := rfl
      idx_lt := fun j hj => absurd hj (hlt j)
      idx_strictly_increasing := fun j hj => absurd hj (hlt j)
      isPullback := ?_
      step := fun j hj => absurd hj (hlt j)
      h_comap_eq_center := fun j hj => absurd hj (hlt j)
      boundary_centers_not_top := fun j hj => absurd hj (hlt j)
      omitted := ?_ }
  · intro j hj
    have hj0 : j = 0 := by
      rw [hn] at hj
      omega
    subst hj0
    have : IsIso (n.stratum_inclusion 0) := by
      rw [blowup_sequence.tower_iso_zero_at_zero]
      infer_instance
    exact is_pullback_of_iso_left (n.stratum_inclusion 0) ψ (c.stratum_inclusion c.length) φ hψ huniq
  · intro i hi _ z hz x' hcon
    obtain ⟨lift_to_cover_exists, h_psi_injective_2, lift_to_cover_unique⟩ := exists_unique_lift_to_cover φ c hinv i (le_of_lt hi)
    have htop : (c.center i).comap lift_to_cover_exists = ⊤ := hinv i hi lift_to_cover_exists h_psi_injective_2
    obtain ⟨w, hw1, exists_lift_with_decomposition⟩ :=
      AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback
        (f := c.stratum_inclusion i) (g := φ) (x := z) (y := x') hcon.symm
    have hfac : Limits.pullback.fst (c.stratum_inclusion i) φ
        = Limits.pullback.snd (c.stratum_inclusion i) φ ≫ lift_to_cover_exists :=
      lift_to_cover_unique _ (Limits.pullback.snd (c.stratum_inclusion i) φ) (Limits.pullback.fst (c.stratum_inclusion i) φ)
        Limits.pullback.condition
    have hza : lift_to_cover_exists.base ((Limits.pullback.snd (c.stratum_inclusion i) φ).base w) = z := by
      rw [← hw1]
      show (Limits.pullback.snd (c.stratum_inclusion i) φ ≫ lift_to_cover_exists).base w
        = (Limits.pullback.fst (c.stratum_inclusion i) φ).base w
      rw [hfac]
    have key : (1 : ℕ∞) ≤ ideal_sheaf_order ((c.center i).comap lift_to_cover_exists)
        ((Limits.pullback.snd (c.stratum_inclusion i) φ).base w) := by
      refine le_trans ?_ (comap_ideal_sheaf_stalk_le lift_to_cover_exists (c.center i) _)
      show (1 : ℕ∞) ≤ ideal_sheaf_order (c.center i) (lift_to_cover_exists.base _)
      rw [hza]
      exact (multiplicity_pos_iff_support _ _).2 hz
    rw [htop, ideal_sheaf_order_top_zero] at key
    simp at key

namespace divisor_cover_construction

theorem flat_ideal_sheaf_comap_whole {k : Type u} [Field k] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)} {g : Y ⟶ X}
    [AlgebraicGeometry.Flat g]
    {I : X.IdealSheafData} {I' : Y.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {E' : List Y.IdealSheafData}
    (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (s' : deformation_data_ideal_sheaf_smooth_resolution q I' m E')
    (d : covering_data_ideal_sheaf_smooth_resolution g s'.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence)
    (H : X.IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i))
    (hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j))
    (house_zero_eq_zero_house_function_and_theta_polynomials : iterate_ideal_sheaf_along_sequence s' (H.comap g) 0 =
      (iterate_ideal_sheaf_along_sequence s H 0).comap (d.cochain_morphism_arrow 0 (Nat.zero_le _) 0 (Nat.zero_le _)))
    (hrec : ∀ i : ℕ, i < s.length →
      iterate_ideal_sheaf_along_sequence s H (i + 1) =
        ideal_sheaf_data_ker_of_morphism (s.map i) (s.center i) (iterate_ideal_sheaf_along_sequence s H i))
    (h_sc_t_pow_succ : ∀ j : ℕ, j < s'.length →
      iterate_ideal_sheaf_along_sequence s' (H.comap g) (j + 1) =
        ideal_sheaf_data_ker_of_morphism (s'.map j) (s'.center j) (iterate_ideal_sheaf_along_sequence s' (H.comap g) j))
    (htop : final_ideal_sheaf_data s H = iterate_ideal_sheaf_along_sequence s H s.length)
    (h_in_ideal_prod : final_ideal_sheaf_data s' (H.comap g) = iterate_ideal_sheaf_along_sequence s' (H.comap g) s'.length) :
    final_ideal_sheaf_data s' (H.comap g) = (final_ideal_sheaf_data s H).comap d.top_stratum_inclusion := by
  rw [htop, h_in_ideal_prod]
  exact covering_data_ideal_sheaf_smooth_resolution.flat_ideal_sheaf_terminal_pullback d (iterate_ideal_sheaf_along_sequence s H)
    (iterate_ideal_sheaf_along_sequence s' (H.comap g)) hN hN' house_zero_eq_zero_house_function_and_theta_polynomials hrec h_sc_t_pow_succ

end divisor_cover_construction

end ideal_sheaf_smooth_resolution
