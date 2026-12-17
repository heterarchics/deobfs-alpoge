import Proofs.braid_monodromy_axioms
import Proofs.continuous_root_extension

noncomputable section

open Set Filter Topology Polynomial Equiv Complex Real

namespace bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy

open continuous_root_branches

variable {k d : ℕ}

section Frame

variable (hI : root_bijection_axiom) (hP : gram_and_fibre_conditions) (hk : 0 < k)

private def radius_function : integral_data k d → ℝ := (hI k d hk).choose

private def root_selection_function : integral_data k d × ℂ → ℂ := (hI k d hk).choose_spec.choose

private theorem radius_root_continuity_and_separability : Continuous (radius_function hI hk (d := d)) ∧
    ContinuousOn (root_selection_function hI hk) {w : integral_data k d × ℂ | radius_function hI hk w.1 < ‖w.2‖} ∧
    ∀ (u : integral_data k d) t, radius_function hI hk u < ‖t‖ → t ≠ 0 ∧ (u.F (t ^ k)).Separable ∧
      BijOn (fun t' => root_selection_function hI hk (u, t')) {t' | t' ^ k = t ^ k} ((u.F (t ^ k)).rootSet ℂ) :=
  (hI k d hk).choose_spec.choose_spec

private def bounding_radius (u : integral_data k d) : ℝ := (|radius_function hI hk u| + 1) ^ k

private theorem bounding_radius_at_least_one (u : integral_data k d) : 1 ≤ bounding_radius hI hk u :=
  one_le_pow₀ (by linarith [abs_nonneg (radius_function hI hk u)])

private theorem bounding_radius_continuous : Continuous (bounding_radius hI hk (d := d)) :=
  (((radius_root_continuity_and_separability hI hk).1.abs).add continuous_const).pow k

private theorem root_is_separable_and_is_root {u : integral_data k d} {t T : ℂ} (ht : t ^ k = T)
    (hT : bounding_radius hI hk u ≤ ‖T‖) : (u.F T).Separable ∧ (u.F T).IsRoot (root_selection_function hI hk (u, t)) := by
  obtain ⟨-, hsep, hbij⟩ := (radius_root_continuity_and_separability hI hk).2.2 u t (root_norm_lower_bound hk ht hT)
  subst ht
  refine ⟨hsep, ?_⟩
  have hmem := hbij.mapsTo (show t ∈ {t' | t' ^ k = t ^ k} from rfl)
  rw [mem_rootSet] at hmem
  simpa [aeval_def] using hmem.2

private theorem root_construction_injective {u : integral_data k d} {t t' T : ℂ} (ht : t ^ k = T) (ht' : t' ^ k = T)
    (hT : bounding_radius hI hk u ≤ ‖T‖) (h : root_selection_function hI hk (u, t) = root_selection_function hI hk (u, t')) : t = t' := by
  obtain ⟨-, -, hbij⟩ := (radius_root_continuity_and_separability hI hk).2.2 u t (root_norm_lower_bound hk ht hT)
  exact hbij.injOn (show t ∈ {t'' | t'' ^ k = t ^ k} from rfl)
    (show t' ∈ {t'' | t'' ^ k = t ^ k} by simp [ht, ht']) h

private theorem polynomial_is_separable_root_continuation_monodromy {u : integral_data k d} {T : ℂ} (hT : bounding_radius hI hk u ≤ ‖T‖) :
    (u.F T).Separable := by
  have valuation_subring_integral_2 : T ≠ 0 := by
    rintro rfl; have := bounding_radius_at_least_one hI hk u; simp at hT; linarith
  exact (root_is_separable_and_is_root hI hk (t := kth_root_branch k 0 (log T)) (by rw [kth_root_branch_pow_eq_exp hk, exp_log valuation_subring_integral_2]) hT).1

private theorem root_construction_continuous_on {X : Type*} [TopologicalSpace X] {s : Set X}
    {u : X → integral_data k d} {t T : X → ℂ} (hu : ContinuousOn u s) (ht : ContinuousOn t s)
    (house_pow_le_pow_house : ∀ x ∈ s, t x ^ k = T x) (hT : ∀ x ∈ s, bounding_radius hI hk (u x) ≤ ‖T x‖) :
    ContinuousOn (fun x => root_selection_function hI hk (u x, t x)) s :=
  (radius_root_continuity_and_separability hI hk).2.1.comp (hu.prodMk ht) fun x hx => root_norm_lower_bound hk (house_pow_le_pow_house x hx) (hT x hx)

private def valid_root_set (k d : ℕ) : Set (integral_data k d × ℝ × ℝ) := {q | ∀ t, is_wth_power_form q.1 q.2.1 t}

include hP hk in
private theorem valid_root_set_eventually {u : integral_data k d} {a : ℝ} (h : ∀ t, is_wth_power_form u a t) :
    ∀ᶠ w in 𝓝 (u, a), ∀ t, is_wth_power_form w.1 w.2 t := by
  obtain ⟨ρ, hρ⟩ := ((hP k d hk).2.2 u).2.2.1
  have hopen : IsOpen {w : integral_data k d × ℂ | (w.1.F w.2).Separable} := (hP k d hk).2.1
  let m : (integral_data k d × ℝ) × ℝ → integral_data k d × ℂ := fun z => (z.1.1, (⟨z.1.2, z.2⟩ : ℂ))
  have main_conjunction_third_group_holds : Continuous m := by
    refine continuous_fst.fst.prodMk ?_
    exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_fst.snd.prodMk continuous_snd)
  have h1 : ∀ᶠ w in 𝓝 (u, a), ∀ t ∈ Icc (-(|ρ| + 1)) (|ρ| + 1), is_wth_power_form w.1 w.2 t := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have hm : m ⁻¹' {w : integral_data k d × ℂ | (w.1.F w.2).Separable} ∈ 𝓝 ((u, a), t) :=
      main_conjunction_third_group_holds.continuousAt.preimage_mem_nhds (hopen.mem_nhds (h t))
    filter_upwards [hm] with z hz
    exact hz
  have h2 : ∀ᶠ w in 𝓝 (u, a), ∀ T : ℂ, ρ < ‖T‖ → (w.1.F T).Separable :=
    (continuous_fst.continuousAt (x := (u, a))).eventually hρ
  filter_upwards [h1, h2] with w hw1 exists_lift_with_decomposition t
  by_cases ht : t ∈ Icc (-(|ρ| + 1)) (|ρ| + 1)
  · exact hw1 t ht
  · have ht' : |ρ| + 1 < |t| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with ht | ht
      · exact lt_abs.mpr (Or.inr (by linarith))
      · exact lt_abs.mpr (Or.inl ht)
    have hasFDeriv_im_of_hasDerivAt := Complex.abs_im_le_norm (⟨w.2, t⟩ : ℂ)
    exact exists_lift_with_decomposition _ (by simp only at hasFDeriv_im_of_hasDerivAt; linarith [le_abs_self ρ])

include hP hk in
private theorem valid_root_set_is_open : IsOpen (valid_root_set k d) := by
  refine isOpen_iff_mem_nhds.2 fun q hq => ?_
  exact (continuous_fst.prodMk continuous_snd.fst).continuousAt.eventually
    (valid_root_set_eventually hP hk (u := q.1) (a := q.2.1) hq)

private def depth (u : integral_data k d) (h : ℝ) : ℝ := min h (-bounding_radius hI hk u)

private def homotopy_map (z : unitInterval × valid_root_set k d) : integral_data k d × ℂ :=
  (z.2.1.1, ⟨z.2.1.2.1, depth hI hk z.2.1.1 z.2.1.2.2 +
    (z.1 : ℝ) * (z.2.1.2.2 - depth hI hk z.2.1.1 z.2.1.2.2)⟩)

private theorem homotopy_map_continuous : Continuous (homotopy_map hI hk (d := d)) := by
  have hf := bounding_radius_continuous hI hk (d := d)
  have frame_derivative_formula : Continuous fun z : unitInterval × valid_root_set k d => z.2.1 :=
    continuous_subtype_val.comp continuous_snd
  have h1 : Continuous fun z : unitInterval × valid_root_set k d => z.2.1.2.2 := frame_derivative_formula.snd.snd
  have h2 : Continuous fun z : unitInterval × valid_root_set k d => -bounding_radius hI hk z.2.1.1 :=
    (hf.comp frame_derivative_formula.fst).neg
  unfold homotopy_map depth
  exact frame_derivative_formula.fst.prodMk (continuous_pair_to_complex frame_derivative_formula.snd.fst
    ((h1.min h2).add ((continuous_subtype_val.comp continuous_fst).mul (h1.sub (h1.min h2)))))

private theorem homotopy_polynomial_separable (z : unitInterval × valid_root_set k d) :
    ((homotopy_map hI hk z).1.F (homotopy_map hI hk z).2).Separable :=
  z.2.2 _

private def root_branch (j : Fin k) (q : valid_root_set k d) : ℂ :=
  root_selection_function hI hk (q.1.1, kth_root_branch k j (log ⟨q.1.2.1, depth hI hk q.1.1 q.1.2.2⟩))

private theorem bounded_by_m_plus_one (u : integral_data k d) (h : ℝ) : depth hI hk u h ≤ -bounding_radius hI hk u :=
  min_le_right _ _
private theorem depth_point_in_slit_plane (u : integral_data k d) (a h : ℝ) :
    (⟨a, depth hI hk u h⟩ : ℂ) ∈ slitPlane ∧ bounding_radius hI hk u ≤ ‖(⟨a, depth hI hk u h⟩ : ℂ)‖ := by
  have h1 := bounded_by_m_plus_one hI hk u h
  have h2 := bounding_radius_at_least_one hI hk u
  refine ⟨Or.inr (by simp only; linarith), ?_⟩
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  simp only
  rw [abs_of_neg (by linarith)]
  linarith
private theorem root_branch_continuous (j : Fin k) : Continuous (root_branch hI hk (d := d) j) := by
  have frame_derivative_formula : Continuous fun q : valid_root_set k d => q.1 := continuous_subtype_val
  have hT : Continuous fun q : valid_root_set k d => (⟨q.1.2.1, depth hI hk q.1.1 q.1.2.2⟩ : ℂ) :=
    continuous_pair_to_complex frame_derivative_formula.snd.fst (frame_derivative_formula.snd.snd.min ((bounding_radius_continuous hI hk).comp frame_derivative_formula.fst).neg)
  have hL : Continuous fun q : valid_root_set k d => log ⟨q.1.2.1, depth hI hk q.1.1 q.1.2.2⟩ :=
    continuous_iff_continuousAt.2 fun q =>
      hT.continuousAt.clog (depth_point_in_slit_plane hI hk q.1.1 q.1.2.1 q.1.2.2).1
  rw [← continuousOn_univ]
  refine root_construction_continuous_on hI hk (T := fun q : valid_root_set k d => (⟨q.1.2.1, depth hI hk q.1.1 q.1.2.2⟩ : ℂ))
    frame_derivative_formula.fst.continuousOn ((kth_root_branch_continuous _).comp hL).continuousOn
    (fun q _ => ?_) (fun q _ => (depth_point_in_slit_plane hI hk q.1.1 q.1.2.1 q.1.2.2).2)
  rw [kth_root_branch_pow_eq_exp hk, exp_log (slitPlane_ne_zero (depth_point_in_slit_plane hI hk q.1.1 q.1.2.1 q.1.2.2).1)]

private theorem root_branch_is_root_at_zero (j : Fin k) (q : valid_root_set k d) :
    ((homotopy_map hI hk (0, q)).1.F (homotopy_map hI hk (0, q)).2).IsRoot (root_branch hI hk j q) := by
  have hT : (homotopy_map hI hk (0, q)).2 = ⟨q.1.2.1, depth hI hk q.1.1 q.1.2.2⟩ :=
    Complex.ext rfl (by simp [homotopy_map])
  have sp := depth_point_in_slit_plane hI hk q.1.1 q.1.2.1 q.1.2.2
  rw [hT]
  exact (root_is_separable_and_is_root hI hk ((kth_root_branch_pow_eq_exp hk _ _).trans (exp_log (slitPlane_ne_zero sp.1))) sp.2).2

include hP in
private theorem exists_continuous_root_homotopy (j : Fin k) :
    ∃ G : unitInterval × valid_root_set k d → ℂ, Continuous G ∧
      (∀ z, ((homotopy_map hI hk z).1.F (homotopy_map hI hk z).2).IsRoot (G z)) ∧
      ∀ q, G (0, q) = root_branch hI hk j q :=
  continuous_root_extension_from_base hP hk _ _ (homotopy_map_continuous hI hk) (root_branch_continuous hI hk j)
    (homotopy_polynomial_separable hI hk) (root_branch_is_root_at_zero hI hk j)

include hP in
private def choose_root_homotopy (j : Fin k) : unitInterval × valid_root_set k d → ℂ :=
  (exists_continuous_root_homotopy hI hP hk j).choose

open scoped Classical in
private def root_at_time_one (j : Fin k) (q : integral_data k d × ℝ × ℝ) : ℂ :=
  if hq : q ∈ valid_root_set k d then choose_root_homotopy hI hP hk j (1, ⟨q, hq⟩) else 0

private theorem embedding_at_time_one (q : integral_data k d × ℝ × ℝ) (hq : q ∈ valid_root_set k d) :
    homotopy_map hI hk (1, ⟨q, hq⟩) = (q.1, ⟨q.2.1, q.2.2⟩) :=
  Prod.ext rfl (Complex.ext rfl (by simp [homotopy_map]))
private theorem root_at_time_one_is_root (j : Fin k) {q : integral_data k d × ℝ × ℝ} (hq : q ∈ valid_root_set k d) :
    (q.1.F ⟨q.2.1, q.2.2⟩).IsRoot (root_at_time_one hI hP hk j q) := by
  have hs := (exists_continuous_root_homotopy hI hP hk (d := d) j).choose_spec.2.1 (1, ⟨q, hq⟩)
  rw [embedding_at_time_one hI hk q hq] at hs
  simp only [root_at_time_one, hq, ↓reduceDIte]
  exact hs

private theorem root_at_time_one_uniqueness (j : Fin k) {q : integral_data k d × ℝ × ℝ} (hq : q ∈ valid_root_set k d)
    (g : unitInterval → ℂ) (hg : Continuous g)
    (hr : ∀ s, ((homotopy_map hI hk (s, ⟨q, hq⟩)).1.F (homotopy_map hI hk (s, ⟨q, hq⟩)).2).IsRoot (g s))
    (h₀ : g 0 = root_branch hI hk j ⟨q, hq⟩) : root_at_time_one hI hP hk j q = g 1 := by
  have hs := (exists_continuous_root_homotopy hI hP hk (d := d) j).choose_spec
  have := root_uniqueness_on_connected hP hk (A := unitInterval) (c := fun s => homotopy_map hI hk (s, ⟨q, hq⟩))
    (g₁ := fun s => choose_root_homotopy hI hP hk j (s, ⟨q, hq⟩)) (g₂ := g)
    ((homotopy_map_continuous hI hk).comp (Continuous.prodMk_left _)) (hs.1.comp (Continuous.prodMk_left _)) hg
    (fun s => homotopy_polynomial_separable hI hk _) (fun s => hs.2.1 _) hr (x₀ := 0) ((hs.2.2 _).trans h₀.symm)
  simp only [root_at_time_one, hq, ↓reduceDIte]
  exact congrFun this 1

private theorem root_injectivity_in_j {q : integral_data k d × ℝ × ℝ} (hq : q ∈ valid_root_set k d) :
    Function.Injective fun j => root_at_time_one hI hP hk j q := by
  intro j j' h
  simp only [root_at_time_one, hq, ↓reduceDIte] at h
  have hs := (exists_continuous_root_homotopy hI hP hk (d := d) j).choose_spec
  have hs' := (exists_continuous_root_homotopy hI hP hk (d := d) j').choose_spec
  have := root_uniqueness_on_connected hP hk (A := unitInterval) (c := fun s => homotopy_map hI hk (s, ⟨q, hq⟩))
    (g₁ := fun s => choose_root_homotopy hI hP hk j (s, ⟨q, hq⟩))
    (g₂ := fun s => choose_root_homotopy hI hP hk j' (s, ⟨q, hq⟩))
    ((homotopy_map_continuous hI hk).comp (Continuous.prodMk_left _)) (hs.1.comp (Continuous.prodMk_left _))
    (hs'.1.comp (Continuous.prodMk_left _))
    (fun s => homotopy_polynomial_separable hI hk _) (fun s => hs.2.1 _) (fun s => hs'.2.1 _) (x₀ := 1) h
  have h0 : root_branch hI hk j ⟨q, hq⟩ = root_branch hI hk j' ⟨q, hq⟩ :=
    (hs.2.2 ⟨q, hq⟩).symm.trans ((congrFun this 0).trans (hs'.2.2 ⟨q, hq⟩))
  unfold root_branch at h0
  have sp := depth_point_in_slit_plane hI hk q.1 q.2.1 q.2.2
  have house_pow_le_pow_house : ∀ m : ℤ, kth_root_branch k m (log ⟨q.2.1, depth hI hk q.1 q.2.2⟩) ^ k =
      ⟨q.2.1, depth hI hk q.1 q.2.2⟩ := fun m =>
    (kth_root_branch_pow_eq_exp hk _ _).trans (exp_log (slitPlane_ne_zero sp.1))
  have hm := kth_root_branch_injective_mod_k hk (root_construction_injective hI hk (house_pow_le_pow_house _) (house_pow_le_pow_house _) sp.2 h0)
  have hj := j.2
  have hj' := j'.2
  unfold Int.ModEq at hm
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hj),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hj')] at hm
  exact Fin.ext (by exact_mod_cast hm)

private theorem root_bijection_onto_root_set {q : integral_data k d × ℝ × ℝ} (hq : q ∈ valid_root_set k d) :
    BijOn (fun j => root_at_time_one hI hP hk j q) univ ((q.1.F ⟨q.2.1, q.2.2⟩).rootSet ℂ) := by
  have kernel_nonzero : q.1.F ⟨q.2.1, q.2.2⟩ ≠ 0 := (hq q.2.2).ne_zero
  have hmaps : MapsTo (fun j => root_at_time_one hI hP hk j q) univ ((q.1.F ⟨q.2.1, q.2.2⟩).rootSet ℂ) :=
    fun j _ => (mem_rootSet_of_ne kernel_nonzero).2 (by
      rw [coe_aeval_eq_eval]; exact root_at_time_one_is_root hI hP hk j hq)
  have hinj := root_injectivity_in_j hI hP hk hq
  refine ⟨hmaps, hinj.injOn, ?_⟩
  have total_coeff_degree : (q.1.F ⟨q.2.1, q.2.2⟩).natDegree = k := ((hP k d hk).2.2 q.1).1 _ |>.2
  have hcard : ((q.1.F ⟨q.2.1, q.2.2⟩).rootSet ℂ).ncard ≤ k := by
    have : ((q.1.F ⟨q.2.1, q.2.2⟩).rootSet ℂ).ncard = (q.1.F ⟨q.2.1, q.2.2⟩).natDegree := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
        card_rootSet_eq_natDegree (hq q.2.2) (IsAlgClosed.splits _)]
    exact (this.trans total_coeff_degree).le
  have := Set.eq_of_subset_of_ncard_le (image_subset_iff.2 hmaps) (by
    rw [ncard_image_of_injective _ hinj, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact hcard) (rootSet_finite _ _)
  intro y hy
  rw [← this] at hy
  exact hy

private theorem root_continuity_at_point (j : Fin k) {q : integral_data k d × ℝ × ℝ} (hq : q ∈ valid_root_set k d) :
    ContinuousAt (root_at_time_one hI hP hk j) q := by
  refine ContinuousOn.continuousAt ?_ ((valid_root_set_is_open (d := d) hP hk).mem_nhds hq)
  rw [continuousOn_iff_continuous_domRestrict]
  have hs := (exists_continuous_root_homotopy hI hP hk (d := d) j).choose_spec
  have : (valid_root_set k d).domRestrict (root_at_time_one hI hP hk j) = fun q' => choose_root_homotopy hI hP hk j (1, q') := by
    funext q'
    simp [root_at_time_one, q'.2]
  rw [this]
  exact hs.1.comp (Continuous.prodMk_right 1)

private theorem root_formula_negative_height (j : Fin k) {u : integral_data k d} {x h : ℝ} (hx : ∀ t, is_wth_power_form u x t)
    (hh : h ≤ -bounding_radius hI hk u) :
    root_at_time_one hI hP hk j (u, x, h) = root_selection_function hI hk (u, kth_root_branch k j (log ⟨x, h⟩)) := by
  have hq : (u, x, h) ∈ valid_root_set k d := hx
  have hd : depth hI hk u h = h := min_eq_left hh
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ s, homotopy_map hI hk (s, ⟨(u, x, h), hq⟩) = homotopy_map hI hk (0, ⟨(u, x, h), hq⟩) := by
    intro s; simp only [homotopy_map, hd, sub_self, mul_zero]
  rw [root_at_time_one_uniqueness hI hP hk j hq (fun _ => root_branch hI hk j ⟨(u, x, h), hq⟩) continuous_const
    (fun s => by rw [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat s]; exact root_branch_is_root_at_zero hI hk j _) rfl]
  simp only [root_branch, hd]

private theorem root_formula_positive_height (j : Fin k) {u : integral_data k d} {a h : ℝ} (ha : bounding_radius hI hk u ≤ a) :
    root_at_time_one hI hP hk j (u, a, h) = root_selection_function hI hk (u, kth_root_branch k j (log ⟨a, h⟩)) := by
  have h_integrable_9 : ∀ t : ℝ, bounding_radius hI hk u ≤ ‖(⟨a, t⟩ : ℂ)‖ := fun t =>
    ha.trans ((le_abs_self a).trans (abs_re_le_norm ⟨a, t⟩))
  have hq : (u, a, h) ∈ valid_root_set k d := fun t => polynomial_is_separable_root_continuation_monodromy hI hk (h_integrable_9 t)
  have hpos : 0 < a := zero_lt_one.trans_le ((bounding_radius_at_least_one hI hk u).trans ha)
  set T : unitInterval → ℂ := fun s => (homotopy_map hI hk (s, ⟨(u, a, h), hq⟩)).2 with hT
  have h_continuous_4 : Continuous T :=
    continuous_snd.comp ((homotopy_map_continuous hI hk).comp (continuous_id.prodMk continuous_const))
  have h_swap_in_slit_plane : ∀ s, T s ∈ slitPlane := fun s => Or.inl hpos
  have valuation_subring_integral_2 : ∀ s, T s ≠ 0 := fun s => slitPlane_ne_zero (h_swap_in_slit_plane s)
  have hLc : Continuous fun s => kth_root_branch k j (log (T s)) :=
    (kth_root_branch_continuous _).comp
      (continuous_iff_continuousAt.2 fun s => (continuousAt_clog (h_swap_in_slit_plane s)).comp h_continuous_4.continuousAt)
  have house_pow_le_pow_house : ∀ s, kth_root_branch k j (log (T s)) ^ k = T s := fun s => by
    rw [kth_root_branch_pow_eq_exp hk, exp_log (valuation_subring_integral_2 s)]
  rw [root_at_time_one_uniqueness hI hP hk j hq (fun s => root_selection_function hI hk (u, kth_root_branch k j (log (T s))))
    (continuousOn_univ.1 (root_construction_continuous_on hI hk continuousOn_const hLc.continuousOn
      (fun s _ => house_pow_le_pow_house s) (fun s _ => h_integrable_9 _)))
    (fun s => (root_is_separable_and_is_root hI hk (house_pow_le_pow_house s) (h_integrable_9 _)).2) (by simp [hT, homotopy_map, root_branch])]
  simp [hT, homotopy_map]

private theorem root_formula_reflected_height (j : Fin k) {u : integral_data k d} {a h : ℝ} (ha : bounding_radius hI hk u ≤ a)
    (hh : 0 < h) :
    root_at_time_one hI hP hk j (u, -a, h) = root_selection_function hI hk (u, kth_root_branch k (j - 1) (log ⟨-a, h⟩)) := by
  have h_integrable_9 : ∀ t : ℝ, bounding_radius hI hk u ≤ ‖(⟨-a, t⟩ : ℂ)‖ := fun t =>
    ha.trans ((le_abs_self a).trans (by simpa using abs_re_le_norm (⟨-a, t⟩ : ℂ)))
  have hq : (u, -a, h) ∈ valid_root_set k d := fun t => polynomial_is_separable_root_continuation_monodromy hI hk (h_integrable_9 t)
  have hpos : 0 < a := zero_lt_one.trans_le ((bounding_radius_at_least_one hI hk u).trans ha)
  set T : unitInterval → ℂ := fun s => (homotopy_map hI hk (s, ⟨(u, -a, h), hq⟩)).2 with hT
  have h_continuous_4 : Continuous T :=
    continuous_snd.comp ((homotopy_map_continuous hI hk).comp (continuous_id.prodMk continuous_const))
  have h_swap_in_slit_plane : ∀ s, -T s ∈ slitPlane := fun s => Or.inl (by simp [hT, homotopy_map, hpos])
  have valuation_subring_integral_2 : ∀ s, T s ≠ 0 := fun s => neg_ne_zero.1 (slitPlane_ne_zero (h_swap_in_slit_plane s))
  have hLc : Continuous fun s => kth_root_branch k j (log (-T s) - π * I) :=
    (kth_root_branch_continuous _).comp ((continuous_iff_continuousAt.2 fun s =>
      ContinuousAt.comp (g := log) (f := fun s => -T s) (continuousAt_clog (h_swap_in_slit_plane s)) h_continuous_4.neg.continuousAt).sub continuous_const)
  have house_pow_le_pow_house : ∀ s, kth_root_branch k j (log (-T s) - π * I) ^ k = T s := fun s => by
    rw [kth_root_branch_pow_eq_exp hk, Complex.exp_sub, exp_log (neg_ne_zero.2 (valuation_subring_integral_2 s)), exp_pi_mul_I]
    ring
  have h_key : depth hI hk u h < 0 :=
    (min_le_right _ _).trans_lt (by linarith [bounding_radius_at_least_one hI hk u])
  rw [root_at_time_one_uniqueness hI hP hk j hq (fun s => root_selection_function hI hk (u, kth_root_branch k j (log (-T s) - π * I)))
    (continuousOn_univ.1 (root_construction_continuous_on hI hk continuousOn_const hLc.continuousOn
      (fun s _ => house_pow_le_pow_house s) (fun s _ => h_integrable_9 _)))
    (fun s => (root_is_separable_and_is_root hI hk (house_pow_le_pow_house s) (h_integrable_9 _)).2)]
  · have h1 : T 1 = ⟨-a, h⟩ := by simp [hT, homotopy_map]
    simp only [h1]
    rw [log_neg_upper_half (T := ⟨-a,         h⟩) hh, kth_root_branch_shift]
  · have h0 : T 0 = ⟨-a, depth hI hk u h⟩ := by simp [hT, homotopy_map]
    simp only [h0]
    rw [log_neg_lower_half (T := ⟨-a, depth hI hk           u h⟩) h_key]
    rfl
private def root_permutation_property (u : integral_data k d) (a b h : ℝ) (σ : Perm (Fin k)) : Prop :=
  ∀ j, ∃ η : ℝ → ℂ, ContinuousOn η (Icc a b) ∧ (∀ x ∈ Icc a b, (u.F ⟨x, h⟩).IsRoot (η x)) ∧
    η a = root_at_time_one hI hP hk j (u, a, h) ∧ η b = root_at_time_one hI hP hk (σ j) (u, b, h)

private theorem root_permutation_exists {u : integral_data k d} {a b h : ℝ} (hA : ext_is_good u a b h) :
    ∃ σ, root_permutation_property hI hP hk u a b h σ := by
  classical
  have hla : (u, a, h) ∈ valid_root_set k d := fun t => (hA.2.1 t).1
  have hlb : (u, b, h) ∈ valid_root_set k d := fun t => (hA.2.1 t).2
  have hc : Continuous fun x : ℝ => (u, (⟨x, h⟩ : ℂ)) := continuous_const.prodMk (continuous_pair_to_complex continuous_id continuous_const)
  have key : ∀ j, ∃ η : ℝ → ℂ, ContinuousOn η (Icc a b) ∧
      (∀ x ∈ Icc a b, (u.F ⟨x, h⟩).IsRoot (η x)) ∧ η a = root_at_time_one hI hP hk j (u, a, h) := by
    intro j
    have hmem : ∀ s : unitInterval, a + (s : ℝ) * (b - a) ∈ Icc a b := fun s =>
      ⟨le_add_of_nonneg_right (mul_nonneg s.2.1 (sub_nonneg.2 hA.1)), by
        nlinarith [s.2.1, s.2.2, sub_nonneg.2 hA.1]⟩
    obtain ⟨G, hG, h_extra_79, h_min_spec⟩ := continuous_root_extension_from_base hP hk (A := Unit)
      (fun z => (u, (⟨a + (z.1 : ℝ) * (b - a), h⟩ : ℂ))) (fun _ => root_at_time_one hI hP hk j (u, a, h))
      (hc.comp ((continuous_const.add (continuous_subtype_val.mul continuous_const)).comp
        continuous_fst)) continuous_const (fun z => hA.2.2 _ (hmem z.1))
      (fun _ => by simpa using root_at_time_one_is_root hI hP hk j hla)
    refine ⟨fun x => G (projIcc 0 1 zero_le_one ((x - a) / (b - a)), ()), ?_, ?_, ?_⟩
    · exact (hG.comp ((continuous_projIcc.comp ((continuous_id.sub continuous_const).div_const _)).prodMk
        continuous_const)).continuousOn
    · intro x hx
      have := h_extra_79 (projIcc 0 1 zero_le_one ((x - a) / (b - a)), ())
      simpa only [projIcc_reconstruct_point hx] using this
    · simpa using h_min_spec ()
  choose η hη hr ha using key
  have hb : ∀ j, ∃ j', η j b = root_at_time_one hI hP hk j' (u, b, h) := by
    intro j
    obtain ⟨j', -, hj'⟩ := (root_bijection_onto_root_set hI hP hk hlb).2.2
      ((mem_rootSet_of_ne (hA.2.2 b ⟨hA.1, le_rfl⟩).ne_zero).2
        (by rw [coe_aeval_eq_eval]; exact hr j b ⟨hA.1, le_rfl⟩))
    exact ⟨j', hj'.symm⟩
  choose τ hτ using hb
  have hinj : Function.Injective τ := by
    intro j j' e
    have h_degree_bound_34 : MapsTo (fun x => a + b - x) (Icc a b) (Icc a b) := fun x hx =>
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h_basis_ext : Continuous fun x : ℝ => a + b - x := continuous_const.sub continuous_id
    have := continuous_root_uniqueness_on_interval hP hk hA.1 (c := fun x => (u, (⟨a + b - x, h⟩ : ℂ)))
      (g₁ := fun x => η j (a + b - x)) (g₂ := fun x => η j' (a + b - x))
      (hc.comp h_basis_ext).continuousOn ((hη j).comp h_basis_ext.continuousOn h_degree_bound_34)
      ((hη j').comp h_basis_ext.continuousOn h_degree_bound_34) (fun x hx => hA.2.2 _ (h_degree_bound_34 hx))
      (fun x hx => hr j _ (h_degree_bound_34 hx)) (fun x hx => hr j' _ (h_degree_bound_34 hx))
      (by show η j (a + b - a) = η j' (a + b - a); rw [add_sub_cancel_left, hτ, hτ, e])
    simp only [add_sub_cancel_right] at this
    exact root_injectivity_in_j hI hP hk hla ((ha j).symm.trans (this.trans (ha j')))
  exact ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hinj),
    fun j => ⟨η j, hη j, hr j, ha j, hτ j⟩⟩

open scoped Classical in
private def choose_root_permutation (u : integral_data k d) (a b h : ℝ) : Perm (Fin k) :=
  if H : ∃ σ, root_permutation_property hI hP hk u a b h σ then H.choose else 1

private theorem chosen_permutation_satisfies_property {u : integral_data k d} {a b h : ℝ} (hA : ext_is_good u a b h) :
    root_permutation_property hI hP hk u a b h (choose_root_permutation hI hP hk u a b h) := by
  unfold choose_root_permutation
  split_ifs with H
  · exact H.choose_spec
  · exact absurd (root_permutation_exists hI hP hk hA) H

private theorem root_index_well_defined {u : integral_data k d} {a b h : ℝ} (hA : ext_is_good u a b h) {j j' : Fin k}
    {η : ℝ → ℂ} (hη : ContinuousOn η (Icc a b)) (hr : ∀ x ∈ Icc a b, (u.F ⟨x, h⟩).IsRoot (η x))
    (ha : η a = root_at_time_one hI hP hk j (u, a, h)) (hb : η b = root_at_time_one hI hP hk j' (u, b, h)) :
    choose_root_permutation hI hP hk u a b h j = j' := by
  obtain ⟨η', eta_bound, hr', ha', hb'⟩ := chosen_permutation_satisfies_property hI hP hk hA j
  have e := continuous_root_uniqueness_on_interval hP hk hA.1 (c := fun x => (u, (⟨x, h⟩ : ℂ)))
    (continuous_const.prodMk (continuous_pair_to_complex continuous_id continuous_const)).continuousOn eta_bound hη
    (fun x hx => hA.2.2 x hx) hr' hr (ha'.trans ha.symm)
  exact root_injectivity_in_j hI hP hk (q := (u, b, h)) (fun t => (hA.2.1 t).2) (hb'.symm.trans (e.trans hb))

private theorem root_index_eventually_constant (u : integral_data k d) :
    ∀ᶠ h in atBot, ∀ a b, ext_is_good u a b h → choose_root_permutation hI hP hk u a b h = 1 := by
  filter_upwards [eventually_le_atBot (-bounding_radius hI hk u)] with h hh a b hA
  have hneg : h < 0 := hh.trans_lt (by linarith [bounding_radius_at_least_one hI hk u])
  have h_integrable_9 : ∀ x : ℝ, bounding_radius hI hk u ≤ ‖(⟨x, h⟩ : ℂ)‖ := fun x => by
    have := abs_im_le_norm (⟨x, h⟩ : ℂ)
    simp only at this
    linarith [neg_le_abs h]
  have h_swap_in_slit_plane : ∀ x : ℝ, (⟨x, h⟩ : ℂ) ∈ slitPlane := fun x => Or.inr hneg.ne
  refine Equiv.ext fun j => ?_
  have house_pow_le_pow_house : ∀ x : ℝ, kth_root_branch k j (log ⟨x, h⟩) ^ k = ⟨x, h⟩ := fun x => by
    rw [kth_root_branch_pow_eq_exp hk, exp_log (slitPlane_ne_zero (h_swap_in_slit_plane x))]
  have hLc : Continuous fun x : ℝ => kth_root_branch k j (log ⟨x, h⟩) :=
    (kth_root_branch_continuous _).comp (continuous_iff_continuousAt.2 fun x =>
      ContinuousAt.comp (g := Complex.log) (continuousAt_clog (h_swap_in_slit_plane x)) (continuous_pair_to_complex continuous_id continuous_const).continuousAt)
  rw [Perm.one_apply]
  exact root_index_well_defined hI hP hk hA (η := fun x => root_selection_function hI hk (u, kth_root_branch k j (log ⟨x, h⟩)))
    (root_construction_continuous_on hI hk continuousOn_const hLc.continuousOn (fun x _ => house_pow_le_pow_house x)
      (fun x _ => h_integrable_9 x))
    (fun x _ => (root_is_separable_and_is_root hI hk (house_pow_le_pow_house x) (h_integrable_9 x)).2)
    (root_formula_negative_height hI hP hk j (fun t => (hA.2.1 t).1) hh).symm
    (root_formula_negative_height hI hP hk j (fun t => (hA.2.1 t).2) hh).symm

private theorem root_index_eventually_same_cycle (u : integral_data k d) : ∀ᶠ a in atTop, ext_is_good u (-a) a a ∧
    ∀ j j', (choose_root_permutation hI hP hk u (-a) a a).SameCycle j j' := by
  filter_upwards [eventually_ge_atTop (bounding_radius hI hk u)] with a ha
  have hpos : 0 < a := zero_lt_one.trans_le ((bounding_radius_at_least_one hI hk u).trans ha)
  have hasFDeriv_re_of_hasDerivAt : ∀ x t : ℝ, |x| = a → bounding_radius hI hk u ≤ ‖(⟨x, t⟩ : ℂ)‖ := fun x t hx => by
    have := abs_re_le_norm (⟨x, t⟩ : ℂ)
    simp only at this
    linarith
  have hasFDeriv_im_of_hasDerivAt : ∀ x : ℝ, bounding_radius hI hk u ≤ ‖(⟨x, a⟩ : ℂ)‖ := fun x => by
    have := abs_im_le_norm (⟨x, a⟩ : ℂ)
    simp only at this
    rw [abs_of_pos hpos] at this
    linarith
  have hA : ext_is_good u (-a) a a := ⟨by linarith, fun t =>
    ⟨polynomial_is_separable_root_continuation_monodromy hI hk (hasFDeriv_re_of_hasDerivAt _ t (by simp [abs_of_pos hpos])),
      polynomial_is_separable_root_continuation_monodromy hI hk (hasFDeriv_re_of_hasDerivAt _ t (abs_of_pos hpos))⟩,
    fun x _ => polynomial_is_separable_root_continuation_monodromy hI hk (hasFDeriv_im_of_hasDerivAt x)⟩
  refine ⟨hA, ?_⟩
  set σ := choose_root_permutation hI hP hk u (-a) a a with hσ
  have h_swap_in_slit_plane : ∀ x : ℝ, (⟨x, a⟩ : ℂ) ∈ slitPlane := fun x => Or.inr hpos.ne'
  have house_pow_le_pow_house : ∀ (m : ℤ) (x : ℝ), kth_root_branch k m (log ⟨x, a⟩) ^ k = ⟨x, a⟩ := fun m x => by
    rw [kth_root_branch_pow_eq_exp hk, exp_log (slitPlane_ne_zero (h_swap_in_slit_plane x))]
  have reduce_polynomial_identity_to_S : ∀ j : Fin k, ((σ j : ℕ) : ℤ) ≡ (j : ℤ) - 1 [ZMOD k] := by
    intro j
    have hLc : Continuous fun x : ℝ => kth_root_branch k ((j : ℤ) - 1) (log ⟨x, a⟩) :=
      (kth_root_branch_continuous _).comp (continuous_iff_continuousAt.2 fun x =>
        ContinuousAt.comp (g := Complex.log) (continuousAt_clog (h_swap_in_slit_plane x)) (continuous_pair_to_complex continuous_id continuous_const).continuousAt)
    obtain ⟨η', eta_bound, hr', ha', hb'⟩ := chosen_permutation_satisfies_property hI hP hk hA j
    have e := continuous_root_uniqueness_on_interval hP hk hA.1 (c := fun x => (u, (⟨x, a⟩ : ℂ)))
      (g₂ := fun x => root_selection_function hI hk (u, kth_root_branch k ((j : ℤ) - 1) (log ⟨x, a⟩)))
      (continuous_const.prodMk (continuous_pair_to_complex continuous_id continuous_const)).continuousOn eta_bound
      (root_construction_continuous_on hI hk continuousOn_const hLc.continuousOn (fun x _ => house_pow_le_pow_house _ x)
        (fun x _ => hasFDeriv_im_of_hasDerivAt x))
      (fun x hx => hA.2.2 x hx) hr' (fun x _ => (root_is_separable_and_is_root hI hk (house_pow_le_pow_house _ x) (hasFDeriv_im_of_hasDerivAt x)).2)
      (ha'.trans (root_formula_reflected_height hI hP hk j ha hpos))
    rw [hb', root_formula_positive_height hI hP hk _ ha] at e
    exact kth_root_branch_injective_mod_k hk (root_construction_injective hI hk (house_pow_le_pow_house _ a) (house_pow_le_pow_house _ a) (hasFDeriv_im_of_hasDerivAt a) e)
  have tower_growth_result : ∀ (n : ℕ) (j : Fin k), (((σ ^ n) j : ℕ) : ℤ) ≡ (j : ℤ) - n [ZMOD k] := by
    intro n
    induction n with
    | zero => intro j; simp [Int.ModEq.refl]
    | succ n ih =>
      intro j
      rw [pow_succ', Perm.mul_apply]
      have := (reduce_polynomial_identity_to_S ((σ ^ n) j)).trans ((ih j).sub_right 1)
      push_cast
      convert this using 1
      ring
  intro j j'
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = ((j : ℤ) - j') % k :=
    ⟨_, Int.toNat_of_nonneg (Int.emod_nonneg _ hk'.ne')⟩
  refine ⟨n, ?_⟩
  rw [zpow_natCast]
  apply Fin.ext
  have h1 := tower_growth_result n j
  rw [hn] at h1
  have h2 : (j : ℤ) - ((j : ℤ) - j') % k ≡ j' [ZMOD k] := by
    have h3 : (j : ℤ) - ((j : ℤ) - j') % k ≡ (j : ℤ) - ((j : ℤ) - j') [ZMOD k] :=
      Int.ModEq.sub_left _ (Int.mod_modEq _ _)
    simpa using h3
  have h4 := h1.trans h2
  have e1 := Int.emod_eq_of_lt (a := (((σ ^ n) j : ℕ) : ℤ)) (b := (k : ℤ))
    (by positivity) (by exact_mod_cast ((σ ^ n) j).2)
  have e2 := Int.emod_eq_of_lt (a := ((j' : ℕ) : ℤ)) (b := (k : ℤ)) (by positivity)
    (by exact_mod_cast j'.2)
  unfold Int.ModEq at h4
  omega

private def build_frame : Frame k d where
  Y := root_at_time_one hI hP hk
  M := choose_root_permutation hI hP hk
  line _ _ _ hl := ⟨root_bijection_onto_root_set hI hP hk hl, fun j => root_continuity_at_point hI hP hk j hl,
    valid_root_set_eventually hP hk hl⟩
  cross _ _ _ _ j hA := chosen_permutation_satisfies_property hI hP hk hA j
  low := root_index_eventually_constant hI hP hk
  top := root_index_eventually_same_cycle hI hP hk

end Frame

theorem main_result_root_continuation_monodromy_3 : root_bijection_and_covering_analyticity_imply_derivation_unit := fun hI hP _ _ hk => ⟨build_frame hI hP hk⟩

end bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy
