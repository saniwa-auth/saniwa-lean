import Tests.Orders

register_decision_ids orders/design/default

#guard_msgs (drop info) in
load_in_both_orders "../Models/Orders/Positions.lean"
