import Mathlib

set_option autoImplicit false

noncomputable section
namespace almost_complex_lattice_automorphic.N.A
open Module Submodule
variable {G : Type} [LieRing G] [LieAlgebra ℝ G]

abbrev ad (x : G) : End ℝ G := LieAlgebra.ad ℝ G x
def ev (h : G) (c : ℝ) : Submodule ℝ G := (ad h).eigenspace c
theorem J_mem_ev_J {h x : G} {c : ℝ} : x ∈ ev h c ↔ ⁅h, x⁆ = c • x := End.mem_eigenspace_iff
def diagonalizable_ad (h : G) : Prop := ⨆ c, ev h c = ⊤
def ad_invariant_submodule_filtration_weight_decomposition (h : G) (S : Submodule ℝ G) : Prop := ∀ x ∈ S, ⁅h, x⁆ ∈ S
def exists_commute (S : Submodule ℝ G) : Submodule ℝ G := ⨅ s ∈ S, LinearMap.ker (ad s)
def joint_range (S : Submodule ℝ G) : Submodule ℝ G := ⨆ s ∈ S, LinearMap.range (ad s)
theorem mem_iff_ad_zero {S : Submodule ℝ G} {x : G} : x ∈ exists_commute S ↔ ∀ s ∈ S, ⁅s, x⁆ = 0 := by simp [exists_commute]

theorem bracket_eigenvalue_sum {h x y : G} {a b : ℝ} (hx : ⁅h, x⁆ = a • x) (hy : ⁅h, y⁆ = b • y) : ⁅h, ⁅x, y⁆⁆ = (a + b) • ⁅x, y⁆ := by
  rw [leibniz_lie, hx, hy, smul_lie, lie_smul, add_smul]
theorem eigenspace_invariant_if_commute {h h' : G} (e : ⁅h', h⁆ = 0) (c : ℝ) : ad_invariant_submodule_filtration_weight_decomposition h (ev h' c) := fun x hx =>
  J_mem_ev_J.2 (by simpa using bracket_eigenvalue_sum (e.trans (zero_smul ℝ h).symm) (J_mem_ev_J.1 hx))
theorem ad_invariant_submodule_filtration_weight_decomposition.good_map_inter {h : G} {S T : Submodule ℝ G} (a : ad_invariant_submodule_filtration_weight_decomposition h S) (b : ad_invariant_submodule_filtration_weight_decomposition h T) : ad_invariant_submodule_filtration_weight_decomposition h (S ⊓ T) :=
  fun x hx => ⟨a x hx.1, b x hx.2⟩
theorem eigenvalue_supremum {h : G} {κ : Type} {S : κ → Submodule ℝ G} (a : ∀ i, ad_invariant_submodule_filtration_weight_decomposition h (S i)) : ad_invariant_submodule_filtration_weight_decomposition h (⨆ i, S i) := fun _ hx =>
  (iSup_le fun c x hx => mem_iSup_of_mem c (a c x hx) : _ ≤ (⨆ i, S i).comap (ad h)) hx
theorem eigenvalue_uniqueness_filtration_weight_decomposition {h x : G} {a b : ℝ} (x0 : x ≠ 0) (ha : ⁅h, x⁆ = a • x) (hb : ⁅h, x⁆ = b • x) : a = b :=
  smul_left_injective ℝ x0 (ha.symm.trans hb)

theorem degree_threshold_bound {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℝ} (h : ∑ i, |m i| ≤ 2) (z : ∀ i, ∃ k : ℤ, m i = k) :
    (∀ j, m j = 0) ∨ ∃ (a b : ι) (σ τ : ℝ), (σ = 1 ∨ σ = -1) ∧ (τ = 0 ∨ τ = 1 ∨ τ = -1) ∧
      (∀ j, m j = (if j = a then σ else 0) + if j = b then τ else 0) ∧
      (∀ s : Finset ι, ∑ i ∈ s, m i = (if a ∈ s then σ else 0) + if b ∈ s then τ else 0) ∧
      ∀ l : ι → ℝ, ∑ i, l i * m i = l a * σ + l b * τ := by
  have st : ∀ m : ι → ℝ, (∀ i, ∃ k : ℤ, m i = k) → (∀ j, m j = 0) ∨ ∃ (a : ι) (σ : ℝ) (m' : ι → ℝ), (σ = 1 ∨ σ = -1) ∧
      (∀ j, m j = (if j = a then σ else 0) + m' j) ∧ ∑ i, |m i| = 1 + ∑ i, |m' i| ∧ ∀ i, ∃ k : ℤ, m' i = k := fun m z => by
    refine or_iff_not_imp_left.2 fun n => ?_
    obtain ⟨a, ha⟩ := not_forall.1 n
    obtain ⟨k, hk⟩ := z a
    obtain ⟨σ, s1, s2⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ |k| = 1 + |k - σ| := by
      have : k ≠ 0 := fun e => ha (by simp [hk, e])
      rcases this.lt_or_gt with e | e
      · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg e, abs_of_nonpos (by omega)]; ring⟩
      · exact ⟨1, Or.inl rfl, by rw [abs_of_pos e, abs_of_nonneg (by omega)]; ring⟩
    refine ⟨a, σ, Function.update m a (k - σ : ℤ), by exact_mod_cast s1, fun j => ?_, ?_, fun i => ?_⟩
    · by_cases e : j = a <;> simp [e, hk]
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← add_assoc,
        Function.update_self, hk]
      congr 1
      · exact_mod_cast s2
      · exact Finset.sum_congr rfl fun j e => by rw [Function.update_of_ne (Finset.ne_of_mem_erase e)]
    · rw [Function.update_apply]
      split_ifs
      exacts [⟨_, rfl⟩, z i]
  refine (st m z).imp_right fun ⟨a, σ, m', s1, s2, cancellation_mod_three, existence_bound_nat_param⟩ => ?_
  obtain ⟨b, τ, t1, t2⟩ : ∃ (b : ι) (τ : ℝ), (τ = 0 ∨ τ = 1 ∨ τ = -1) ∧ ∀ j, m' j = if j = b then τ else 0 := by
    rcases st m' existence_bound_nat_param with e | ⟨b, τ, m'', t1, t2, sum_bounded_by_next_growth, -⟩
    · exact ⟨a, 0, Or.inl rfl, by simpa using e⟩
    · refine ⟨b, τ, Or.inr t1, fun j => ?_⟩
      have := Finset.single_le_sum (f := fun i => |m'' i|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
      rw [t2, abs_nonpos_iff.1 (by linarith : |m'' j| ≤ 0), add_zero]
  simp only [t2] at s2
  exact ⟨a, b, σ, τ, s1, t1, s2, fun s => by simp [s2, Finset.sum_add_distrib],
    fun l => by simp [s2, mul_add, Finset.sum_add_distrib]⟩

variable [FiniteDimensional ℝ G]
theorem coefficients_small_mod_p {h : G} {S P : Submodule ℝ G} (d : diagonalizable_ad h) (s : ad_invariant_submodule_filtration_weight_decomposition h S) (H : ∀ (c : ℝ), ∀ x ∈ S, ⁅h, x⁆ = c • x → x ∈ P) :
    S ≤ P := (Submodule.eq_iSup_inf_genEigenspace (f := ad h) 1 s d).le.trans
  (iSup_le fun c x hx => H c x hx.1 (J_mem_ev_J.1 hx.2))

def h_lift_zmod {ι : Type} (e f : ι → G) (i : ι) : G := (-4 : ℝ) • ⁅e i, f i⁆
structure period_domain_seminorm_axiom_bundle {ι : Type} [Fintype ι] (e f : ι → G) : Prop where
  exp_decay_factor : ∀ i j, ⁅e i, e j⁆ = 0
  d_dx2 : ∀ i j, ⁅f i, f j⁆ = 0
  eval_shifted : ∀ i j, i ≠ j → ⁅e i, f j⁆ = 0
  he : ∀ i, ⁅h_lift_zmod e f i, e i⁆ = (2 : ℝ) • e i
  hf : ∀ i, ⁅h_lift_zmod e f i, f i⁆ = (-2 : ℝ) • f i
  ad_double_root_element : ∀ i, diagonalizable_ad (h_lift_zmod e f i)
  wt : ∀ (m : ι → ℝ) (x : G), x ≠ 0 → (∀ i, ⁅h_lift_zmod e f i, x⁆ = m i • x) → ∑ i, |m i| ≤ 2 ∧ ∀ i, ∃ k : ℤ, m i = k

omit [FiniteDimensional ℝ G] in
theorem coroot_orthogonal_to_commuting {ι : Type} {e f : ι → G} {i : ι} {x : G} (a : ⁅e i, x⁆ = 0) (b : ⁅f i, x⁆ = 0) : ⁅h_lift_zmod e f i, x⁆ = 0 := by
  simp [h_lift_zmod, a, b]

namespace period_domain_seminorm_axiom_bundle
variable {ι : Type} [Fintype ι] [DecidableEq ι] {e f : ι → G} (F : period_domain_seminorm_axiom_bundle e f)
def shifted_set (e f : ι → G) (s : Finset ι) : G := ∑ i ∈ s, h_lift_zmod e f i
def has_transition (e f : ι → G) (l : ι → ℝ) : G := ∑ i, l i • h_lift_zmod e f i
section
omit [FiniteDimensional ℝ G] [DecidableEq ι]
omit [Fintype ι] in
theorem bracket_partial_sum_eigenvalue {m : ι → ℝ} {x : G} (h : ∀ i, ⁅h_lift_zmod e f i, x⁆ = m i • x) (s : Finset ι) :
    ⁅shifted_set e f s, x⁆ = (∑ i ∈ s, m i) • x := by simp [shifted_set, sum_lie, h, Finset.sum_smul]
theorem bracket_linear_combination_eigenvalue_coroot_bracket_relations {m : ι → ℝ} {x : G} (h : ∀ i, ⁅h_lift_zmod e f i, x⁆ = m i • x) (l : ι → ℝ) :
    ⁅has_transition e f l, x⁆ = (∑ i, l i * m i) • x := by simp [has_transition, sum_lie, h, Finset.sum_smul, mul_smul]
include F
theorem coroot_commutes_with_other_e {i j : ι} (n : i ≠ j) : ⁅h_lift_zmod e f i, e j⁆ = 0 :=
  coroot_orthogonal_to_commuting (F.exp_decay_factor i j) (by rw [← lie_skew, F.eval_shifted j i n.symm, neg_zero])
theorem hf' {i j : ι} (n : i ≠ j) : ⁅h_lift_zmod e f i, f j⁆ = 0 := coroot_orthogonal_to_commuting (F.eval_shifted i j n) (F.d_dx2 i j)
theorem mapped_G_satisfies_condition (i j : ι) : ⁅h_lift_zmod e f i, h_lift_zmod e f j⁆ = 0 := by
  by_cases n : i = j
  · rw [n, lie_self]
  · conv_lhs => rw [h_lift_zmod.eq_1 e f j, lie_smul, leibniz_lie, F.coroot_commutes_with_other_e n, F.hf' n]
    simp
theorem partial_sum_commutes_with_coroot (s : Finset ι) (j : ι) : ⁅shifted_set e f s, h_lift_zmod e f j⁆ = 0 := by simp [shifted_set, sum_lie, F.mapped_G_satisfies_condition]
theorem linear_combination_commutes_with_coroot (l : ι → ℝ) (j : ι) : ⁅has_transition e f l, h_lift_zmod e f j⁆ = 0 := by simp [has_transition, sum_lie, F.mapped_G_satisfies_condition]
end
include F

theorem lift_equiv {S P : Submodule ℝ G} (st : ∀ i, ad_invariant_submodule_filtration_weight_decomposition (h_lift_zmod e f i) S)
    (H : ∀ m : ι → ℝ, ∀ x ∈ S, x ≠ 0 → (∀ i, ⁅h_lift_zmod e f i, x⁆ = m i • x) → x ∈ P) : S ≤ P := by
  have : ∀ (s : Finset ι) (S : Submodule ℝ G), (∀ i, ad_invariant_submodule_filtration_weight_decomposition (h_lift_zmod e f i) S) →
      (∀ m : ι → ℝ, ∀ x ∈ S, (∀ i ∈ s, ⁅h_lift_zmod e f i, x⁆ = m i • x) → x ∈ P) → S ≤ P := fun s => by
    induction s using Finset.induction_on with
    | empty => exact fun S _ H x hx => H 0 x hx (by simp)
    | insert i s _ ih =>
      refine fun S st H => coefficients_small_mod_p (F.ad_double_root_element i) (st i) fun c x a b => ih (S ⊓ ev (h_lift_zmod e f i) c)
        (fun j => (st j).good_map_inter (eigenspace_invariant_if_commute (F.mapped_G_satisfies_condition i j) c)) (fun m y hy hm => H (Function.update m i c) y hy.1 fun j hj => ?_)
        ⟨a, J_mem_ev_J.2 b⟩
      rw [Function.update_apply]
      split_ifs with k
      · exact k ▸ J_mem_ev_J.1 hy.2
      · exact hm j ((Finset.mem_insert.1 hj).resolve_left k)
  exact this Finset.univ S st fun m x a b => (eq_or_ne x 0).elim (· ▸ P.zero_mem) fun n => H m x a n fun i =>
    b i (Finset.mem_univ i)

theorem tower_one_lower_bound {s : Finset ι} {c : ℝ} (hc : 2 < |c|) {x : G} (h : ⁅shifted_set e f s, x⁆ = c • x) : x = 0 :=
  F.lift_equiv (P := ⊥) (fun i => eigenspace_invariant_if_commute (F.partial_sum_commutes_with_coroot s i) c) (fun m x a n b => absurd ((Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _).trans (F.wt m x n b).1))
    (eigenvalue_uniqueness_filtration_weight_decomposition n (J_mem_ev_J.1 a) (bracket_partial_sum_eigenvalue b s) ▸ not_le.2 hc)) (J_mem_ev_J.2 h)

theorem A_one_is {i : ι} {c : ℝ} (hc : 2 < |c|) {x : G} (h : ⁅h_lift_zmod e f i, x⁆ = c • x) : x = 0 :=
  F.tower_one_lower_bound (s := {i}) hc (by rwa [shifted_set, Finset.sum_singleton])

theorem identity_lift_in_equivalence_class {s : Finset ι} {c : ℝ} (hc : c = 2 ∨ c = -2) {x : G} (h : ⁅shifted_set e f s, x⁆ = c • x) {j : ι} (n : j ∉ s) :
    ⁅h_lift_zmod e f j, x⁆ = 0 := F.lift_equiv (P := LinearMap.ker (ad (h_lift_zmod e f j))) (fun i => eigenspace_invariant_if_commute (F.partial_sum_commutes_with_coroot s i) c)
  (fun m x a n0 b => by
    have k := eigenvalue_uniqueness_filtration_weight_decomposition n0 (J_mem_ev_J.1 a) (bracket_partial_sum_eigenvalue b s)
    have : m j = 0 := by
      rcases degree_threshold_bound (F.wt m x n0 b).1 (F.wt m x n0 b).2 with z | ⟨a, b, σ, τ, s1, s2, cancellation_mod_three, existence_bound_nat_param, -⟩
      · exact z j
      · rw [existence_bound_nat_param] at k
        grind
    exact (b j).trans (by rw [this, zero_smul])) (J_mem_ev_J.2 h)

theorem mono {s t : Finset ι} (h : s ⊆ t) : ev (shifted_set e f s) 2 ≤ ev (shifted_set e f t) 2 := fun x hx => J_mem_ev_J.2 (by
  rw [shifted_set, ← Finset.sum_sdiff h, add_lie, sum_lie, Finset.sum_eq_zero fun j n =>
    F.identity_lift_in_equivalence_class (Or.inl rfl) (J_mem_ev_J.1 hx) (Finset.mem_sdiff.1 n).2, zero_add]
  exact J_mem_ev_J.1 hx)

theorem composite_bracket_diagonalizable_ad (s : Finset ι) : diagonalizable_ad (shifted_set e f s) := top_le_iff.1 (F.lift_equiv (fun _ _ _ => trivial) fun m _ _ _ b =>
  mem_iSup_of_mem (∑ i ∈ s, m i) (J_mem_ev_J.2 (bracket_partial_sum_eigenvalue b s)))

theorem lift_matrix_invariance {l : ι → ℝ} (p_adic_prime_nonzero : ∀ i, 0 < l i) {s : Finset ι} (up : ∀ i ∈ s, ∀ j ∉ s, l j < l i) {W : Submodule ℝ G}
    (st : ∀ i, ad_invariant_submodule_filtration_weight_decomposition (h_lift_zmod e f i) W) (hW : ∀ x ∈ W, x ≠ 0 → ∀ c : ℝ, ⁅has_transition e f l, x⁆ = c • x → 0 ≤ c) {z : G} (hz : z ∈ W) :
    ad_invariant_submodule_filtration_weight_decomposition z (ev (shifted_set e f s) 2) := fun u hu => by
  rw [← lie_skew, neg_mem_iff]
  refine F.lift_equiv (P := (ev (shifted_set e f s) 2).comap (ad u)) st (fun m x a n b => ?_) hz
  have k := hW x a n _ (bracket_linear_combination_eigenvalue_coroot_bracket_relations b l)
  have matrix_left_inverse : 0 ≤ ∑ i ∈ s, m i := by
    rcases degree_threshold_bound (F.wt m x n b).1 (F.wt m x n b).2 with z | ⟨a, b, σ, τ, s1, s2, -, existence_bound_nat_param, iterated_ack_right_bound⟩
    · simp [z]
    · rw [iterated_ack_right_bound] at k
      rw [existence_bound_nat_param]
      have h1 := And.intro (p_adic_prime_nonzero a) (p_adic_prime_nonzero b)
      have h2 := fun x => up a x b
      have h3 := fun x => up b x a
      clear * - k s1 s2 h1 h2 h3
      rcases s1 with rfl | rfl <;> rcases s2 with rfl | rfl | rfl <;> grind
  have unit_shift_lemma := bracket_eigenvalue_sum (J_mem_ev_J.1 hu) (bracket_partial_sum_eigenvalue b s)
  rcases matrix_left_inverse.eq_or_lt with z | z
  · exact J_mem_ev_J.2 (by rwa [← z, add_zero] at unit_shift_lemma)
  · exact J_mem_ev_J.2 (unit_shift_lemma.trans (by simp [F.tower_one_lower_bound (lt_abs.2 (Or.inl (by linarith))) unit_shift_lemma]))
end period_domain_seminorm_axiom_bundle

structure local_data_structure_local_embedding_approximation_2 (𝓡 : Submodule ℝ G → Prop) : Prop where
  inf : ∀ {κ : Type} (S : κ → Submodule ℝ G), (∀ i, 𝓡 (S i)) → 𝓡 (⨅ i, S i)
  sup : ∀ {κ : Type} (S : κ → Submodule ℝ G), (∀ i, 𝓡 (S i)) → 𝓡 (⨆ i, S i)
  exists_commute : ∀ S, 𝓡 S → 𝓡 (exists_commute S)
  joint_range : ∀ S, 𝓡 S → 𝓡 (joint_range S)

omit [FiniteDimensional ℝ G] in
theorem local_data_structure_local_embedding_approximation_2.submodule_property_inf_two {𝓡 : Submodule ℝ G → Prop} (C : local_data_structure_local_embedding_approximation_2 𝓡) {S T : Submodule ℝ G} (a : 𝓡 S) (b : 𝓡 T) : 𝓡 (S ⊓ T) :=
  inf_eq_iInf S T ▸ C.inf _ fun i => by cases i <;> assumption

theorem period_domain_seminorm_axiom_bundle.proportional_entries_from {r : ℕ} {e f : Fin r → G} (F : period_domain_seminorm_axiom_bundle e f) {l : Fin r → ℝ} (p_adic_prime_nonzero : ∀ i, 0 < l i) (analytic : StrictAnti l)
    {𝓡 : Submodule ℝ G → Prop} (C : local_data_structure_local_embedding_approximation_2 𝓡) (R : ∀ c, 𝓡 (ev (period_domain_seminorm_axiom_bundle.has_transition e f l) c)) (s : Finset (Fin r)) :
    𝓡 (ev (period_domain_seminorm_axiom_bundle.shifted_set e f s) 2) := by
  have off : ∀ {i j : Fin r} {c : ℝ} {x : G}, c = 2 ∨ c = -2 → ⁅h_lift_zmod e f i, x⁆ = c • x →
      ⁅h_lift_zmod e f j, x⁆ = (if j = i then c else 0) • x := fun {i j c x} hc h => by
    split_ifs with n
    · rwa [n]
    · rw [zero_smul]
      exact F.identity_lift_in_equivalence_class (s := {i}) hc (by rwa [period_domain_seminorm_axiom_bundle.shifted_set, Finset.sum_singleton]) (by simpa using n)
  have V : ∀ i c, c = 2 ∨ c = -2 → 𝓡 (ev (h_lift_zmod e f i) c) := fun i => by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro c hc
      convert C.submodule_property_inf_two (R (l i * c)) (C.inf (κ := {j // j < i}) _ fun j =>
        C.submodule_property_inf_two (C.exists_commute _ (ih j j.2 2 (Or.inl rfl))) (C.exists_commute _ (ih j j.2 (-2) (Or.inr rfl)))) using 1
      refine le_antisymm (fun x hx => ?_) (le_trans (b := ev (period_domain_seminorm_axiom_bundle.has_transition e f l) (l i * c) ⊓ ⨅ j : {j // j < i}, ev (h_lift_zmod e f j) 0)
        (inf_le_inf_left _ (iInf_mono fun j x hx => J_mem_ev_J.2 ?_)) (F.lift_equiv (fun k => (eigenspace_invariant_if_commute (F.linear_combination_commutes_with_coroot l k) _).good_map_inter
          fun x hx => (mem_iInf _).2 fun j => eigenspace_invariant_if_commute (F.mapped_G_satisfies_condition _ _) _ x ((mem_iInf _).1 hx j)) fun m x a n b => ?_))
      · have k : ∀ j : {j // j < i}, ∀ c', c' = 2 ∨ c' = -2 → x ∈ exists_commute (ev (h_lift_zmod e f j) c') := fun j c' h =>
          mem_iff_ad_zero.2 fun u hu => by
            have a1 := bracket_eigenvalue_sum (J_mem_ev_J.1 hu) (off hc (J_mem_ev_J.1 hx))
            have a2 := bracket_eigenvalue_sum (off h (J_mem_ev_J.1 hu)) (J_mem_ev_J.1 hx)
            rw [if_neg j.2.ne, add_zero] at a1
            rw [if_neg j.2.ne', zero_add] at a2
            by_contra n
            have := eigenvalue_uniqueness_filtration_weight_decomposition n (off h a1) a2
            rw [if_neg j.2.ne'] at this
            grind
        exact ⟨J_mem_ev_J.2 (by simpa using period_domain_seminorm_axiom_bundle.bracket_linear_combination_eigenvalue_coroot_bracket_relations (fun j => off hc (J_mem_ev_J.1 hx)) l),
          (mem_iInf _).2 fun j => ⟨k j _ (Or.inl rfl), k j _ (Or.inr rfl)⟩⟩
      · rw [zero_smul]
        exact coroot_orthogonal_to_commuting (mem_iff_ad_zero.1 hx.1 _ (J_mem_ev_J.2 (F.he _))) (mem_iff_ad_zero.1 hx.2 _ (J_mem_ev_J.2 (F.hf _)))
      · have k := eigenvalue_uniqueness_filtration_weight_decomposition n (J_mem_ev_J.1 a.1) (period_domain_seminorm_axiom_bundle.bracket_linear_combination_eigenvalue_coroot_bracket_relations b l)
        have kappa_injective : ∀ j, j < i → m j = 0 := fun j h => eigenvalue_uniqueness_filtration_weight_decomposition n (b j) (J_mem_ev_J.1 ((mem_iInf _).1 a.2 ⟨j, h⟩))
        have : m i = c := by
          have := p_adic_prime_nonzero i
          rcases degree_threshold_bound (F.wt m x n b).1 (F.wt m x n b).2 with z | ⟨a, b, σ, τ, s1, s2, cancellation_mod_three, -, iterated_ack_right_bound⟩
          · simp only [z, mul_zero, Finset.sum_const_zero] at k
            grind
          · rw [iterated_ack_right_bound] at k
            have h1 := And.intro (p_adic_prime_nonzero a) (p_adic_prime_nonzero b)
            have h2 := And.intro (kappa_injective a) (kappa_injective b)
            have h3 := And.intro (@analytic i a) (@analytic i b)
            rw [cancellation_mod_three, cancellation_mod_three] at h2
            rw [cancellation_mod_three]
            clear * - k s1 s2 h1 h2 h3 hc this
            rcases hc with rfl | rfl <;> rcases s1 with rfl | rfl <;> rcases s2 with rfl | rfl | rfl <;> grind
        exact J_mem_ev_J.2 (this ▸ b i)
  let K : Fin r → End ℝ G := fun j => (ad (h_lift_zmod e f j) - 1) * (ad (h_lift_zmod e f j) - 2) * ad (period_domain_seminorm_axiom_bundle.has_transition e f l)
  have coefficient_sum_type : ∀ {m : Fin r → ℝ} {x : G}, (∀ i, ⁅h_lift_zmod e f i, x⁆ = m i • x) → ∀ j,
      K j x = ((m j - 1) * (m j - 2) * ∑ i, l i * m i) • x := fun {m x} b j => by
    simp only [K, End.mul_apply, LieAlgebra.ad_apply, period_domain_seminorm_axiom_bundle.bracket_linear_combination_eigenvalue_coroot_bracket_relations b, map_smul, LinearMap.sub_apply, b, End.one_apply,
      End.ofNat_apply, lie_sub, lie_smul, lie_nsmul]
    module
  have has_unit_determinant_submatrix : ∀ i j, ad_invariant_submodule_filtration_weight_decomposition (h_lift_zmod e f i) (LinearMap.ker (K j)) := fun i j x hx => by
    have : ⊤ ≤ LinearMap.ker (K j * ad (h_lift_zmod e f i) - ad (h_lift_zmod e f i) * K j) := F.lift_equiv (fun _ _ _ => trivial)
      fun m x _ _ b => by simp [b, coefficient_sum_type b, smul_comm (m i)]
    simpa [show K j x = 0 from hx] using this (mem_top (x := x))
  have positive_valuation_set : ∀ j, joint_range (ev (h_lift_zmod e f j) 2) ≤ LinearMap.ker (K j) := fun j => iSup₂_le fun u hu => by
    rw [LinearMap.range_eq_map, map_le_iff_le_comap]
    refine F.lift_equiv (fun _ _ _ => trivial) fun m x _ n b => ?_
    have b' := fun i => bracket_eigenvalue_sum (off (Or.inl rfl) (J_mem_ev_J.1 hu)) (b i)
    show K j ⁅u, x⁆ = 0
    rw [coefficient_sum_type b', smul_eq_zero, or_iff_not_imp_right]
    intro n'
    have k : ¬ 2 < |(if j = j then (2 : ℝ) else 0) + m j| := fun h => n' (F.A_one_is h (b' j))
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, lt_abs] at k ⊢
    rcases degree_threshold_bound (F.wt m x n b).1 (F.wt m x n b).2 with z | ⟨a, b, σ, τ, s1, s2, cancellation_mod_three, -, iterated_ack_right_bound⟩
    · simp [z]
    · rw [iterated_ack_right_bound]
      have := cancellation_mod_three j
      grind
  convert C.sup (κ := s × s) (fun p => if p.1 = p.2 then ev (h_lift_zmod e f p.1) 2 else joint_range (ev (h_lift_zmod e f p.1) 2) ⊓
    joint_range (ev (h_lift_zmod e f p.2) 2) ⊓ ⨆ c : {c : ℝ // 0 < c}, ev (period_domain_seminorm_axiom_bundle.has_transition e f l) c) fun p => ?_ using 1
  · refine le_antisymm (F.lift_equiv (fun i => eigenspace_invariant_if_commute (F.partial_sum_commutes_with_coroot s i) _) fun m x a n b => ?_) (iSup_le fun ⟨j, k⟩ => ?_)
    · have k := eigenvalue_uniqueness_filtration_weight_decomposition n (J_mem_ev_J.1 a) (period_domain_seminorm_axiom_bundle.bracket_partial_sum_eigenvalue b s)
      have commutator_x : ∀ j, m j = 1 → x ∈ joint_range (ev (h_lift_zmod e f j) 2) := fun j h => mem_iSup_of_mem (e j)
        (mem_iSup_of_mem (J_mem_ev_J.2 (F.he j)) ⟨(-4 : ℝ) • ⁅f j, x⁆, by
          have := b j
          rw [h, one_smul, h_lift_zmod, smul_lie, lie_lie, F.A_one_is (by rw [h]; norm_num) (bracket_eigenvalue_sum (F.he j) (b j)), lie_zero,
            sub_zero] at this
          simpa using this⟩)
      rcases degree_threshold_bound (F.wt m x n b).1 (F.wt m x n b).2 with z | ⟨a, a', σ, τ, s1, s2, cancellation_mod_three, existence_bound_nat_param, iterated_ack_right_bound⟩
      · simp [z] at k
      · rw [existence_bound_nat_param] at k
        obtain ⟨h1, h2, rfl, rfl⟩ : a ∈ s ∧ a' ∈ s ∧ σ = 1 ∧ τ = 1 := by grind
        refine mem_iSup_of_mem (⟨a, h1⟩, ⟨a', h2⟩) ?_
        have := cancellation_mod_three a
        have := cancellation_mod_three a'
        simp only [Subtype.mk.injEq]
        split_ifs with q
        · exact J_mem_ev_J.2 ((b a).trans (by congr 1; grind))
        · exact ⟨⟨commutator_x a (by grind), commutator_x a' (by grind)⟩, mem_iSup_of_mem ⟨∑ i, l i * m i, by
            rw [iterated_ack_right_bound]; linarith [p_adic_prime_nonzero a, p_adic_prime_nonzero a']⟩ (J_mem_ev_J.2 (period_domain_seminorm_axiom_bundle.bracket_linear_combination_eigenvalue_coroot_bracket_relations b l))⟩
    · dsimp only
      split_ifs with q
      · exact le_trans (by rw [period_domain_seminorm_axiom_bundle.shifted_set, Finset.sum_singleton]) (F.mono (Finset.singleton_subset_iff.2 j.2))
      refine (inf_le_inf_right _ (inf_le_inf (positive_valuation_set j) (positive_valuation_set k))).trans (F.lift_equiv (fun i => ((has_unit_determinant_submatrix i j).good_map_inter (has_unit_determinant_submatrix i k)).good_map_inter
        (eigenvalue_supremum fun c => eigenspace_invariant_if_commute (F.linear_combination_commutes_with_coroot l i) _))
        fun m x a n b => J_mem_ev_J.2 ((period_domain_seminorm_axiom_bundle.bracket_partial_sum_eigenvalue b s).trans ?_))
      have c0 : ∑ i, l i * m i ≠ 0 := fun z => n (disjoint_def.1 ((ad (period_domain_seminorm_axiom_bundle.has_transition e f l)).eigenspaces_iSupIndep 0) x
        (J_mem_ev_J.2 (z ▸ period_domain_seminorm_axiom_bundle.bracket_linear_combination_eigenvalue_coroot_bracket_relations b l)) (SetLike.le_def.1 (iSup_le fun c : {c : ℝ // 0 < c} => le_iSup₂_of_le
          (f := fun j (_ : j ≠ 0) => ev (period_domain_seminorm_axiom_bundle.has_transition e f l) j) c.1 c.2.ne' le_rfl) a.2))
      have matrix_right_inverse := (mul_eq_zero.1 ((smul_eq_zero.1 ((coefficient_sum_type b j).symm.trans a.1.1)).resolve_right n)).resolve_right c0
      have matrix_left_inverse := (mul_eq_zero.1 ((smul_eq_zero.1 ((coefficient_sum_type b k).symm.trans a.1.2)).resolve_right n)).resolve_right c0
      congr 1
      rcases degree_threshold_bound (F.wt m x n b).1 (F.wt m x n b).2 with z | ⟨a, a', σ, τ, s1, s2, cancellation_mod_three, existence_bound_nat_param, -⟩
      · simp [z] at matrix_right_inverse
      · rw [existence_bound_nat_param]
        have := cancellation_mod_three j
        have := cancellation_mod_three k
        have := j.2
        have := k.2
        have : j.1 ≠ k.1 := fun h => q (Subtype.ext h)
        grind
  · have v := fun i => V i 2 (Or.inl rfl)
    split_ifs
    exacts [v _, C.submodule_property_inf_two (C.submodule_property_inf_two (C.joint_range _ (v _)) (C.joint_range _ (v _))) (C.sup _ fun c => R _)]

end almost_complex_lattice_automorphic.N.A
